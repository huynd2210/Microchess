# Solving 4×5 Microchess: From Cyclic AO\* to a Zero-Search Exact Oracle

**Result:** 4×5 Microchess (Gardner-style layout with castling, no queens, infinite play = draw) is a **100% mathematically proven DRAW** under perfect play — backed by a **zero-runtime-search `O(1)` oracle** that plays perfectly from Move 1, punishes every human blunder with a forced checkmate (`M<n>`), and displays strictly monotonic draw countdowns (`D<n>` / `D∞`).

This write-up walks through **every algorithm, data structure, and engineering decision** behind the solution, including the honest tradeoffs we made along the way.

---

## 1. The Game & Exact Opening Verdict

```text
    a b c d
5   K N B R   (Black — uppercase, moves down)
4   P . . .
3   . . . .
2   . . . p
1   r b n k   (White — lowercase, moves up, moves first)
```

- **Rules:** Standard chess movement & legality; pawns move 1 square forward (no double-step, no en passant) and promote mandatorily to **R / B / N** (no queens). Castling swaps `d1→b1 / a1→c1` (White) and `a5→c5 / d5→b5` (Black). Checkmate is a loss; stalemate and infinite play are draws (no 50-move or 3-fold repetition history flags — state identity depends *only* on the board + 2 castling bits).
- **Exact Outcome of All 11 Legal White Opening Moves** (verified by `verify_exact.exe` & served by `web/oracle.exe`):

| White Move 1 | Exact Outcome | Distance (`oracle.exe`) | Notes |
| :--- | :---: | :---: | :--- |
| `a1a2`, `b1a2`, `b1d3`, **`c1b3`**, `c1d3`, `d1c2`, `d2d3` | **DRAW** | `D∞` | 7 true drawing openings (`1. c1b3` is White AI's opening) |
| `b1c2` | **Black Wins** | `M1` | Immediate mate-in-1 blunder |
| `a1a3` | **Black Wins** | `≤M47` | Forced checkmate |
| `a1a4` | **Black Wins** | `≤M75` | Forced checkmate |
| `c1a2` | **Black Wins** | `≤M83` | Forced checkmate |

---

## 2. The Core Architecture: Why Three Folders (`tb/` vs `proofs/` vs `exact_proofs/`)?

A 10-piece board has tens of billions of reachable positions — far too large for an exhaustive 10-piece tablebase. On the other hand, pure top-down search gets bogged down in deep 40-ply endgames and giant king-wandering draw cycles at `≤ 6` pieces.

The solution splits the problem into **three complementary layers**:

```text
  [10 pieces: Move 1]
          │
          ▼  proofs/        (17.35 MiB, 12 .txt)  Stage 1: Stand-alone Weak-Draw proof (AI >= Draw)
          │
          ▼  exact_proofs/  ( 9.56 MiB, 14 .bin)  Stage 2: Upgraded >=7-piece Exact Outcome + M<n>/D<n>
          │                  (<=6-piece endgames intentionally gutted & delegated to tb/)
          ▼  tb/            ( 1.42 GiB,  2 .bin)  Bedrock: Exhaustive Strong Solution for ALL <=6 pieces
  [ 2 pieces: Bare Kings]
```

| Folder | Coverage | What It Proves / Stores | Runtime Play (`oracle.exe`)? |
| :--- | :--- | :--- | :---: |
| **`tb/`** | **All** `2–6` pieces (`castle == 0`) | Bottom-up **Strong Solution**: exact `WDL` + globally shortest `M<n>` (`578.9M` states, `899 MiB`) and exact minimax `D<n>`/`D∞` (`185.0M` draw states, `521 MiB`). | **Yes** (`mmap` / `pread`) |
| **`proofs/`** | Reachable `≥ 2` pieces (stand-alone, zero TB!) | **Stage 1 Weak-Draw Proof (`AI >= Draw`)**: plain-text `claim1_white.txt` + 11 `claim2_after_*.txt`. Proves the game is a draw, but doesn't punish `≥ 7`-piece human blunders with mate. | **No** *(audit / Stage 1 input)* |
| **`exact_proofs/`** | Reachable `≥ 7` pieces (+ rare `≤ 6` castling) | **Stage 2 Exact-Outcome Solution**: `12 × exact_claim*.bin` (`54.7 KiB`, `2,966` draw states), `exact_ai_wins.bin` (`1.77 MiB`, `155,017` forced-mate states), and `exact_human_safe.bin` (`7.74 MiB`, `811,242` human-defense witness states). | **Yes** *(except `exact_human_safe.bin`, audit only)* |

**Why do we need *both* `tb/` and `exact_proofs/` at runtime?**
Because Microchess starts with **10 pieces** while `tb/` only covers **`≤ 6` pieces**. `exact_proofs/` intentionally guts the `≤ 6`-piece endgame (keeping runtime proof data down to just **`~1.83 MiB`**!) and hands off seamlessly to `tb/` the moment captures reduce the board to `≤ 6` pieces.

---

## 3. Data Structures That Made It Fast

### 3.1 20-Bit Mover-POV Bitboards & 53-Bit Exact Keys (`solver/game.hpp`)
- The 4×5 board has only **20 squares** (`0 = a5 .. 19 = d1`), so every piece bitboard fits in a single `uint32_t` (`0xFFFFF`) and sliding attacks (`rook_attacks`, `bishop_attacks`) run in a few `countr_zero` / `countl_zero` instructions against compile-time `constexpr` rays.
- **Mover-POV normalization**: After every ply, the board rotates 180° (`sq -> 19 - sq`) and colors swap — cutting state space in half and unifying White/Black move generation.
- **Zero-collision 53-bit state key**: Every position (board + 2 castling bits) packs losslessly into **53 bits** of a `uint64_t`. When `castle == 0`, horizontal mirroring (`sq -> sq ^ 3`) canonicalizes the key for another exact 2× reduction (`col(wk) ∈ {0, 1}`, zero self-symmetric boards!).

### 3.2 32-Byte Cache-Aligned TT Slots (`solver/ao_solver.cpp`)
```cpp
struct alignas(32) Slot {
    u64 key_flags;     // [0..52] exact pos | [53] holder | [54..55] Status | [56] CHOICE | [57] IN_PATH | [58] USED
    u32 pn, dn;        // 32-bit proof / disproof numbers
    u32 choice;        // winning/drawing child TT slot index
    u32 prov_epoch;    // O(1) epoch validity for provisional cycle closures
    u16 prov_max_rely; // deepest ancestor depth relied on (or stack depth when IN_PATH)
    u16 prov_min_rely; // shallowest ancestor depth relied on
    u32 pad;
};
```
- **2 slots per 64-byte cache line** (zero cache-line straddling), **non-evicting** open-addressed hashing (`mix64` + linear probing), and an explicit heap `frames_` stack so recursion depth never overflows the OS stack.

### 3.3 Dense Combinatorial Tablebase Indexing (`solver/tb_lookup.hpp`)
- `microchess_tb6.bin` partitions all `2..6`-piece positions into material slices `(wP, bP, wR, wB, wN, bR, bB, bN)` and encodes each state in **`O(1)`** via:
  - **135 canonical non-adjacent king pairs** (`col(wk) ∈ {0, 1}`, eliminating illegal adjacent kings and halving the table via horizontal mirror symmetry),
  - Combinatorial rank of pawns (restricted to ranks 2–4 — 12 squares, never rank 1/5) and remaining non-pawn pieces.
- **1 byte per state** encodes both WDL and exact DTM: even `0..250` = LOSS in `v` plies (`0` = checkmate), odd `1..251` = WIN in `v` plies, `252/253` = capped `≥252/253`, `254` = `TB_DRAW`, `255` = `TB_ILLEGAL`.

### 3.4 Popcount Rank-Indexed Draw Distances (`solver/dtd_gen.cpp`)
- Only **19.6%** of `TB6` slots (`185,008,986` entries) are `TB_DRAW`. Storing 2 bytes `(dtd_ai, dtd_hu)` across the entire flat `TB6` index would waste `~1.8 GiB`.
- Instead, `microchess_dtd6.bin` stores a **1-bit-per-entry `draw_bits` bitvector + `uint32_t block_prefix` cumulative popcount table + dense `(dtd_ai, dtd_hu)` byte arrays** — shrinking the file to **`521.43 MiB`** while keeping **`O(1)` lookup** via a single `std::popcount`!

---

## 4. The Five Algorithms (Step-by-Step)

### Algorithm 1 — Stand-Alone Cyclic AO\* (`solver/ao_solver.cpp` → `proofs/*.txt`)
To prove a game with repetition draws, we split the game into two symmetric **Holder-Safety claims**:
- **Claim 1 (`Holder = White`)**: Can White avoid checkmate forever (`White >= Draw`)?
- **Claim 2 (`Holder = Black`, ×11 openings)**: After each of White's 11 opening moves, can Black avoid checkmate forever (`Black >= Draw`)?

If both prove `SAFE`, the game is a mathematical **DRAW**.

Three subtle algorithmic choices made Cyclic AO\* converge cleanly without memory blowup or false proofs:
1. **Sub-additive DAG aggregation (`damp_k = 0`)**: Standard `df-pn` sums child proof numbers (`Σ dn`), which double-counts shared transpositions and causes exponential blowup in cyclic chess graphs. Using **`max + (unsolved_cnt - 1)`** fixes DAG overcounting.
2. **1 + ε Threshold Scaling (`eps_shift = 2`, i.e., `1.25×`)**: Prevents `df-pn` from thrashing endlessly back and forth between two nearly-tied branches.
3. **Sound Cycle Promotion (`IN_PATH` + `promote_closed_component`)**: Hitting an ancestor on the active path (`F_IN_PATH`) means Holder survived around a loop — returning provisional safety tagged with `min_rely = dep(ancestor)`. We **never** mark a node permanently `ST_SAFE` while it still relies on an ancestor above it (`min_rely < dep`). Only when a subgraph closes with `min_rely >= dep` does a DFS verify every Holder move and *all* Opponent replies stay inside the closed set, then permanently promotes the SCC to `ST_SAFE`.

### Algorithm 2 — Multi-Threaded Bucketed Retrograde (`solver/tb_gen.cpp` → `tb/microchess_tb6.bin`)
- Sweeps bottom-up in strict topological order of `(total_men, total_pawns)` so captures and promotions only ever look back into already-completed waves.
- Solves coupled dual material slice pairs `{S, S^T}` in parallel across CPU threads using distance buckets (`DTM = 0, 1, 2, ...`):
  - Any parent of a `LOSS(d)` becomes `WIN(d+1)`.
  - Any parent whose remaining unknown-child counter `rem` reaches `0` becomes `LOSS(d+1)`.
  - Anything unreached when all buckets drain is mathematically a `TB_DRAW`.
- Runs a **100% exhaustive forward Bellman audit** over all `578,863,952` states (`0` errors) before writing disk.

### Algorithm 3 — Two-Player Minimax Draw-Distance Retrograde (`solver/dtd_gen.cpp` → `tb/microchess_dtd6.bin`)
Over the `185,008,986` `TB_DRAW` states in `TB6`, computes two coupled minimax distances to terminal draws (stalemate or both-sides insufficient material):
- `dtd_ai(p) = 1 + min_{m ∈ DRAW} dtd_hu(apply(p, m))` *(AI minimizes plies to draw)*
- `dtd_hu(p) = 1 + max_{m ∈ DRAW} dtd_ai(apply(p, m))` *(Human delays as long as possible)*

Any draw state never reached by the backward wavefront is exact **`D∞`** (human can force infinite shuffling). Every finite state satisfies strict ply-by-ply monotonicity (`D20 → D19 → … → D0`; `D20 → D16 → D17` is mathematically impossible).

### Algorithm 4 — Exact-Outcome Upgrader (`solver/upgrade_exact.cpp` → `exact_proofs/*.bin`)
Stage 1 (`proofs/*.txt`) only proved *"AI never loses"* — so if the human blundered at 8 pieces, AI could lazily hold a draw instead of mating! `upgrade_exact.cpp` upgrades all 12 claims to **exact `WIN`/`DRAW`/`LOSS`**:
- Pre-seeds Human-safety (`DRAW`) knowledge for free from the 12 verified Stage 1 certificates.
- For every reachable `≥ 7`-piece human move along AI's strategy, runs a shared-TT multi-threaded Cyclic AO\* proof anchored at `TB6`:
  - **Human blunder (`AI_WIN`)**: prunes the old draw subtree and writes a compact, strictly acyclic forced-mate DAG into the shared **`exact_ai_wins.bin`** (`155,017` canonical states).
  - **True draw (`DRAW`)**: writes a verified closed Human-safety witness into **`exact_human_safe.bin`** (`811,242` states), proving no forced mate was missed.

### Algorithm 5 — Fixed-Point Distance Baking & Zero-Trust Auditing (`bake_exact_dists.cpp`, `verify_exact.cpp`)
- **`bake_exact_dists.cpp`** runs fixed-point minimax over the `≥ 7`-piece proof graphs anchored by `TB6` + `DTD6`:
  - Tightens `exact_ai_wins.bin` so `dtm_ai(u) == 1 + dtm_hu(child)` with **zero slack**.
  - Upgrades all 12 `exact_claim*.bin` files to **`MCEXC2`** format containing precomputed `(dtd_ai, dtd_hu)` on every `≥ 7`-piece state, then verifies strict monotonicity on every edge + 10,000 simulated games.
- **`verify_exact.cpp`** & **`independent_verify.py`** independently audit **all 4 theorems on raw un-symmetrized boards** (no symmetry trust): AI `>= Draw`, `AI_WIN` strictly acyclic checkmate (3-color DFS), every `DRAW` backed by a closed Human-safety witness, and full 11-opening coverage.

---

## 5. Key Engineering Decisions & Honest Caveats

1. **Why 12 separate `exact_claim*.bin` files + 1 shared `exact_ai_wins.bin`?**
   - **Shared `exact_ai_wins.bin`**: Forced checkmates are universal & color-symmetric (mirror-deduplicated mover-POV), so all 12 claims share one table.
   - **Split `exact_claim*.bin` (`54.7 KiB` total)**: Purely engineering convenience for per-opening checkpointing, resuming, independent auditing, and claim-specific `D<n>` baking. (The 4 losing White openings — `a1a3, a1a4, b1c2, c1a2` — are literally **40-byte** header-only files that immediately hand off to `exact_ai_wins.bin`!) Bundling all 13 runtime files into 1 single `~1.83 MiB` file is straightforward if ever desired.
2. **Honest Caveat on Distance Optimality (`≥ 7` vs `≤ 6` pieces):**
   - **Game Outcome (`WIN` / `DRAW` / `LOSS`)**: **100% globally proven optimal everywhere**, from Move 1 (10 pieces) to 2 pieces.
   - **Distances (`M<n>` / `D<n>`) at `≤ 6` pieces (`tb/`)**: **100% globally optimal** (exhaustive retrograde over all legal moves, zero pruning).
   - **Distances (`M<n>` / `D<n>`) at `≥ 7` pieces (`exact_proofs/`)**: **Exact, zero-slack, and strictly monotonic for AI's stored strategy** — mathematically a **proven upper bound** (`true_global_DTM ≤ M<n>`). Because AO\* stops after finding its first winning/drawing branch per AI node, a shorter mate or draw *could* exist in theory on an unexpanded `≥ 7`-piece AI move.
3. **Zero-Search `O(1)` Web UI (`web/oracle.cpp` + `web/server.py`):**
   - `oracle.exe` starts in **`~0.1s`**, uses `mmap` (or `--low-ram` `pread` at `~25 MB` RAM for Render/Docker), and answers every position, legal-move badge, optimal AI reply, `M<n>`, and `D<n>/D∞` in **`O(1)`** with zero runtime search.

---

## 6. Quick Start: Run, Verify, or Rebuild

### Play Against the Perfect-Play Oracle (Web UI)
```powershell
# Windows one-click launch (opens http://127.0.0.1:8080):
.\run_webapp.cmd

# Or manually (Linux / macOS / Windows):
python web/server.py --port 8080 --low-ram
```

### Independently Audit All Proofs (0 Errors Required)
```powershell
# Audit Stage 2 Exact-Outcome Solution (raw un-symmetrized boards):
.\solver\verify_exact.exe exact_proofs tb\microchess_tb6.bin

# Audit Stage 1 Weak-Draw certificates with pure-Python rules (zero shared C++ code):
python solver/independent_verify.py proofs/claim1_white.txt
```

### Rebuild Binaries (MSVC x64 / GCC)
```powershell
# Windows (MSVC x64 Developer Command Prompt):
cl /nologo /O2 /EHsc /std:c++20 solver\tb_gen.cpp           /Fe:solver\tb_gen.exe
cl /nologo /O2 /EHsc /std:c++20 solver\dtd_gen.cpp          /Fe:solver\dtd_gen.exe
cl /nologo /O2 /EHsc /std:c++20 solver\ao_solver.cpp        /Fe:solver\ao_solver.exe
cl /nologo /O2 /EHsc /std:c++20 solver\upgrade_exact.cpp    /Fe:solver\upgrade_exact.exe
cl /nologo /O2 /EHsc /std:c++20 solver\bake_exact_dists.cpp /Fe:solver\bake_exact_dists.exe
cl /nologo /O2 /EHsc /std:c++20 solver\verify_exact.cpp     /Fe:solver\verify_exact.exe
cl /nologo /O2 /EHsc /std:c++20 web\oracle.cpp              /Fe:web\oracle.exe
```

*(Download the prebuilt `TB6` + `DTD6` tablebases from [Hugging Face (`NyanDoggo/Microchess-Tablebase`)](https://huggingface.co/datasets/NyanDoggo/Microchess-Tablebase) or see [tb/README.md](tb/README.md) to regenerate them locally. For an interactive visual walkthrough of the algorithms & bit-packing, open [blog.html](blog.html).)*
