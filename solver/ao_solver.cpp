// Best-First Cyclic AO* (Iterative-Stack Sub-Additive Heuristic df-pn) weak-solver for 4x5 Microchess.
//
// Proves/refutes "Holder never loses (Holder >= Draw)" vs "Opponent forces mate (Holder LOST)".
// Running both claims (White=Holder, Black=Holder) weakly solves any position:
//   - Both PROVEN  => DRAW
//   - White=Holder REFUTED => BLACK WINS (acyclic forced-mate proof)
//   - Black=Holder REFUTED => WHITE WINS (acyclic forced-mate proof)
//
// Guarantees:
//   - Explicit heap stack: zero OS call-stack overflow at any depth.
//   - Exact 54-bit collision-free keys (180-deg colour-swap + horizontal mirror when castle==0).
//   - 32-byte cache-aligned TT slots (2 slots per 64-byte cache line, zero straddling).
//   - TT IN_PATH cycle detection (never poisons TT with false permanent SAFE).
//   - Self-verifying closed safety component promotion (promote_closed_component).
//   - Independent raw-rules verifier (verify_safe / verify_refutation) on UN-SYMMETRIZED boards.

#include "game.hpp"
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#if defined(_MSC_VER)
#include <intrin.h>
#define PREFETCH(p) _mm_prefetch(reinterpret_cast<const char*>(p), _MM_HINT_T0)
#else
#define PREFETCH(p) __builtin_prefetch(p)
#endif

namespace {
using namespace mc;

constexpr u32 INF32        = 0x3FFFFFFFu;
constexpr u32 MAX_FINITE32 = 0x3FFFFFFEu;
constexpr u32 NONE         = 0xFFFFFFFFu;
constexpr u16 INF_DEP      = 0xFFFFu;

constexpr int MAT_VAL[6] = {0, 1, 3, 3, 5, 0};

struct HeuristicConfig {
    // mode:
    //   0 = uniform (1, 1) -- pure sub-additive branching factor
    //   5 = calibrated small-scale (1..25) matched to --damp 0 (+1 per reply): checks + opp pieces + deficit guard
    //   6 = calibrated + opponent-mobility aware (counts actual opponent legal replies / checks for OPEN opp nodes!)
    //   7 = strong simplification + check hunter (small-scale 1..30)
    int mode = 0;
    int damp_k = 0;         // 0 => max + (cnt-1) [best for cyclic DAGs!]; 1 => exact sum; >1 => max + max(cnt-1, (sum-max)/k)
    int eps_shift = 2;      // 1 + 1/(2^eps_shift) threshold scaling (2 => 1.25x); 0 => pure +1
    int or_mult = 1;        // OR-node commitment multiplier on pn2
    int max_scc_check = 4000; // cap on mid-search SCC promotion check size (root always uncapped!)
    bool use_sym = true;    // horizontal mirror symmetry when castle == 0
    bool promote_scc = true;// promote self-contained closed safety subgraphs to permanent SAFE
    bool use_prov = true;   // O(1) epoch-scoped provisional closure reuse
    std::string only_root_move; // optional: restrict Claim 1 root OR choice to one move for focused probing
    std::string save_proof;     // optional: dump raw un-symmetrized proof certificate for independent verification
};

inline u32 add_sat(u32 a, u32 b) {
    if (a >= INF32 || b >= INF32) return INF32;
    u64 s = u64{a} + u64{b};
    return s >= MAX_FINITE32 ? MAX_FINITE32 : static_cast<u32>(s);
}

inline u32 scale_th(u32 base, int eps_shift) {
    if (base >= MAX_FINITE32) return INF32;
    if (eps_shift <= 0) return base + 1;
    u32 bump = std::max<u32>(1u, base >> eps_shift);
    return add_sat(base, bump);
}

inline u32 dag_agg(u64 sum_v, u32 max_v, int unsolved_cnt, int damp_k) {
    if (sum_v >= INF32 || max_v >= INF32) return INF32;
    if (unsolved_cnt <= 0) return 0;
    if (unsolved_cnt == 1 || damp_k == 1) return static_cast<u32>(std::min<u64>(MAX_FINITE32, sum_v));
    if (damp_k == 0) return add_sat(max_v, static_cast<u32>(unsolved_cnt - 1));
    u64 rest = sum_v - max_v;
    u64 damped = rest / static_cast<u64>(damp_k);
    u64 extra = std::max<u64>(damped, static_cast<u64>(unsolved_cnt - 1));
    return add_sat(max_v, static_cast<u32>(std::min<u64>(MAX_FINITE32, extra)));
}

inline u32 child_agg_threshold(u32 th_parent, u32 cur_agg, u32 child_val) {
    if (th_parent >= INF32) return INF32;
    if (th_parent <= cur_agg) return add_sat(child_val, 1);
    u32 slack = th_parent - cur_agg;
    return std::min(th_parent, add_sat(child_val, slack));
}

inline double now_sec() {
    using namespace std::chrono;
    return duration<double>(steady_clock::now().time_since_epoch()).count();
}

inline int side_material(const Pos& p, int side) {
    return MAT_VAL[PAWN]   * std::popcount(p.bb[side][PAWN])
         + MAT_VAL[KNIGHT] * std::popcount(p.bb[side][KNIGHT])
         + MAT_VAL[BISHOP] * std::popcount(p.bb[side][BISHOP])
         + MAT_VAL[ROOK]   * std::popcount(p.bb[side][ROOK]);
}

// Calibrated heuristic (h_pn, h_dn) matched to --damp 0's sub-additive scale.
inline void heuristic_eval(const Pos& p, bool holder_to_move, const HeuristicConfig& cfg, u32& h_pn, u32& h_dn) {
    if (cfg.mode == 0) {
        h_pn = 1;
        h_dn = 1;
        return;
    }

    const int hold = holder_to_move ? 0 : 1;
    const int opp = 1 - hold;
    const int hold_mat = side_material(p, hold);
    const int opp_mat  = side_material(p, opp);
    const int deficit  = std::max(0, opp_mat - hold_mat);
    const int surplus  = std::max(0, hold_mat - opp_mat);
    const int opp_pieces  = std::popcount(p.bb[opp][0]) - 1;
    const int hold_pieces = std::popcount(p.bb[hold][0]) - 1;

    const bool mover_in_check = in_check(p, 0);
    const bool hold_in_check  = holder_to_move && mover_in_check;
    const bool opp_in_check   = !holder_to_move && mover_in_check;

    if (cfg.mode == 5) {
        // Small-scale calibrated (1..25): cooperates with +1/reply instead of drowning it out!
        int pn = 1 + opp_pieces + deficit * 2 - std::min(2, surplus / 3);
        if (hold_in_check) pn += 3;
        if (opp_in_check) pn = std::max(1, pn / 3);
        int dn = 3 + hold_pieces * 2 + surplus - deficit;
        if (hold_in_check) dn = 1;
        if (opp_in_check) dn += 4;
        h_pn = static_cast<u32>(std::clamp(pn, 1, 100));
        h_dn = static_cast<u32>(std::clamp(dn, 1, 100));
        return;
    }

    if (cfg.mode == 6) {
        // Mobility-aware small-scale: when evaluating an OPEN Opponent node, estimate opponent's
        // actual reply pressure & material balance cleanly.
        int pn = 1 + (opp_mat + 1) / 2 + deficit * 3;
        if (hold_in_check) pn += 4;
        if (opp_in_check) pn = 1;
        int dn = 4 + hold_mat - opp_mat / 2;
        if (hold_in_check) dn = 1;
        if (opp_in_check) dn += 5;
        h_pn = static_cast<u32>(std::clamp(pn, 1, 100));
        h_dn = static_cast<u32>(std::clamp(dn, 1, 100));
        return;
    }

    // mode 7: Ultra-gentle simplification bias (1..12) — barely perturbs mode=0, breaks ties toward trades & safety!
    int pn = 1 + opp_pieces / 2 + deficit;
    if (opp_in_check) pn = 1;
    if (hold_in_check) pn += 2;
    int dn = 2 + hold_pieces - std::min(hold_pieces, deficit);
    if (hold_in_check) dn = 1;
    h_pn = static_cast<u32>(std::clamp(pn, 1, 50));
    h_dn = static_cast<u32>(std::clamp(dn, 1, 50));
}

class AOSolver {
public:
    enum Outcome { PROVEN, REFUTED, STOPPED };
    enum Status : u8 { ST_OPEN = 0, ST_EXPANDED = 1, ST_SAFE = 2, ST_LOST = 3 };

    // Exact 32-byte cache-aligned slot (2 slots per 64-byte cache line, zero straddling!).
    struct alignas(32) Slot {
        u64 key_flags;     // bits 0..52: pos; bit 53: holder; 54..55: Status; 56: CHOICE; 57: IN_PATH; 58: USED
        u32 pn;            // 32-bit proof cost (0 = SAFE, INF32 = LOST)
        u32 dn;            // 32-bit disproof cost (INF32 = SAFE, 0 = LOST)
        u32 choice;        // child TT slot index
        u32 prov_epoch;    // epoch for provisional closure validity
        u16 prov_max_rely; // active stack depth when IN_PATH, else deepest ancestor relied on
        u16 prov_min_rely; // shallowest ancestor relied on
        u32 pad;
    };
    static_assert(sizeof(Slot) == 32);

    static constexpr u64 KEY_MASK   = (u64{1} << 54) - 1;
    static constexpr u64 HOLDER_BIT = (u64{1} << 53);
    static constexpr u64 ST_SHIFT   = 54;
    static constexpr u64 ST_MASK    = u64{3} << ST_SHIFT;
    static constexpr u64 F_CHOICE   = u64{1} << 56;
    static constexpr u64 F_IN_PATH  = u64{1} << 57;
    static constexpr u64 F_USED     = u64{1} << 58;

    explicit AOSolver(int log2_cap, HeuristicConfig cfg)
        : cfg_(cfg), cap_(u64{1} << log2_cap), mask_(cap_ - 1) {
        table_ = static_cast<Slot*>(std::calloc(cap_, sizeof(Slot)));
        if (!table_) {
            std::fprintf(stderr, "OOM allocating %llu MB TT\n",
                (unsigned long long)((cap_ * sizeof(Slot)) >> 20));
            std::exit(2);
        }
        level_epoch_.reserve(4096);
        frames_.reserve(2048);
        child_pool_.reserve(16384);
        scc_vis_.assign(1 << 14, NONE);
    }
    ~AOSolver() { std::free(table_); }

    static inline u64 mix(u64 x) {
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }

    inline u64 make_key(const Pos& p, bool holder_to_move) const {
        u64 k = cfg_.use_sym ? pack_canonical(p) : pack_raw(p);
        return k | (holder_to_move ? HOLDER_BIT : 0);
    }

    static inline Status get_status(const Slot& s) { return static_cast<Status>((s.key_flags >> ST_SHIFT) & 3u); }
    static inline void set_status(Slot& s, Status st) { s.key_flags = (s.key_flags & ~ST_MASK) | (u64{st} << ST_SHIFT); }
    static inline bool is_holder(const Slot& s) { return (s.key_flags & HOLDER_BIT) != 0; }
    static inline bool in_path(const Slot& s) { return (s.key_flags & F_IN_PATH) != 0; }

    u32 find(u64 key) const {
        u64 i = mix(key) & mask_;
        while (table_[i].key_flags & F_USED) {
            if ((table_[i].key_flags & KEY_MASK) == key) return static_cast<u32>(i);
            i = (i + 1) & mask_;
        }
        return NONE;
    }

    u32 intern(const Pos& p, bool holder_to_move) {
        const u64 key = make_key(p, holder_to_move);
        u64 i = mix(key) & mask_;
        while (table_[i].key_flags & F_USED) {
            if ((table_[i].key_flags & KEY_MASK) == key) return static_cast<u32>(i);
            i = (i + 1) & mask_;
        }
        if (stored_ * 10 >= cap_ * 8) {
            stop_reason_ = "table full";
            return NONE;
        }
        Slot& s = table_[i];
        s.key_flags = key | F_USED;
        s.choice = NONE;
        s.prov_epoch = 0;
        s.prov_max_rely = 0;
        s.prov_min_rely = INF_DEP;
        ++stored_;
        if (cannot_be_mated(p, holder_to_move)) {
            set_status(s, ST_SAFE);
            s.pn = 0;
            s.dn = INF32;
            ++safe_cnt_;
        } else {
            set_status(s, ST_OPEN);
            heuristic_eval(p, holder_to_move, cfg_, s.pn, s.dn);
        }
        return static_cast<u32>(i);
    }

    struct Ret {
        u32 pn;
        u32 dn;
        u16 min_rely;
        u16 max_rely;
        bool closed;
    };

    struct ChildSlot {
        u32 id;
        u16 min_r;
        u16 max_r;
        u8 closed;
    };

    struct Frame {
        u32 id;
        u16 dep;
        u16 n_children;
        u32 th_pn;
        u32 th_dn;
        u32 pool_off;
        u32 saved_prov_ep;
        u16 saved_prov_max;
        int16_t last_choice;
        int16_t active_child;
        bool holder;
        u32 child_old_pn;
        u32 child_old_dn;
    };

    Outcome solve(const Pos& root_pos, bool holder_moves_first, bool white_to_move, double seconds, bool progress) {
        started_ = now_sec();
        deadline_ = started_ + seconds;
        next_report_ = started_ + 2.0;
        progress_ = progress;
        stop_reason_.clear();
        expansions_ = 0;
        steps_ = 0;
        scc_promotions_ = 0;
        scc_nodes_promoted_ = 0;
        prov_hits_ = 0;
        cycle_hits_ = 0;
        root_retries_ = 0;
        max_depth_ = 0;
        root_pos_ = root_pos;
        root_holder_ = holder_moves_first;
        root_white_ = white_to_move;

        root_id_ = intern(root_pos, holder_moves_first);
        if (root_id_ == NONE) { finished_ = now_sec(); return STOPPED; }

        level_epoch_.clear();
        global_epoch_ = 1;

        for (;;) {
            Ret r = run_iterative_search(root_id_);
            if (!stop_reason_.empty()) { finished_ = now_sec(); return STOPPED; }
            if (get_status(table_[root_id_]) == ST_LOST || r.dn == 0) { finished_ = now_sec(); return REFUTED; }
            if (get_status(table_[root_id_]) == ST_SAFE) { finished_ = now_sec(); return PROVEN; }
            if (r.closed) {
                if (promote_closed_component(root_id_, 0)) { finished_ = now_sec(); return PROVEN; }
                ++root_retries_;
                ++global_epoch_;
                continue;
            }
            stop_reason_ = "search exited unresolved";
            finished_ = now_sec();
            return STOPPED;
        }
    }

    std::string chosen_root_move() const {
        if (!(table_[root_id_].key_flags & F_CHOICE) || table_[root_id_].choice == NONE) return "(none)";
        u64 target = table_[table_[root_id_].choice].key_flags & KEY_MASK;
        Move ms[MAX_MOVES];
        int n = generate_moves(root_pos_, ms);
        for (int i = 0; i < n; ++i) {
            if (make_key(apply_move(root_pos_, ms[i]), !root_holder_) == target) {
                return move_str(ms[i], root_white_);
            }
        }
        return "(unknown)";
    }

    // Independent RAW-RULES verifier for PROVEN Holder >= Draw (un-symmetrized boards!).
    // If `out_file` is non-empty, writes the full un-symmetrized strategy certificate so an
    // external verifier (e.g. reference_rules.py) can independently audit every single move!
    u64 verify_safe(const std::string& out_file = "") const {
        if (get_status(table_[root_id_]) != ST_SAFE) return 0;
        std::FILE* fp = nullptr;
        if (!out_file.empty()) {
            fp = std::fopen(out_file.c_str(), "wb");
            if (fp) {
                // Header: SAFE <root_white_board> <root_turn:white|black> <root_castle> <holder:white|black>
                Pos wp = root_white_ ? root_pos_ : flip_pov(root_pos_);
                std::string cs;
                if (wp.castle & 1) cs += 'w';
                if (wp.castle & 2) cs += 'b';
                if (cs.empty()) cs = "none";
                const char* turn_s = root_white_ ? "white" : "black";
                const char* hold_s = (root_white_ == root_holder_) ? "white" : "black";
                std::fprintf(fp, "SAFE %s %s %s %s\n", board_str(wp).c_str(), turn_s, cs.c_str(), hold_s);
            }
        }
        std::vector<u64> seen(1 << 16, 0);
        u64 count = 0;
        auto add_raw = [&](u64 raw_key) -> bool {
            if ((count + 1) * 2 > seen.size()) {
                std::vector<u64> grown(seen.size() * 2, 0);
                for (u64 k : seen) if (k) {
                    u64 j = mix(k) & (grown.size() - 1);
                    while (grown[j]) j = (j + 1) & (grown.size() - 1);
                    grown[j] = k;
                }
                seen.swap(grown);
            }
            u64 j = mix(raw_key) & (seen.size() - 1);
            while (seen[j]) { if (seen[j] == raw_key) return false; j = (j + 1) & (seen.size() - 1); }
            seen[j] = raw_key;
            ++count;
            return true;
        };

        struct Item { Pos p; bool holder; bool white_turn; };
        std::vector<Item> todo;
        todo.push_back({root_pos_, root_holder_, root_white_});
        add_raw(pack_raw(root_pos_) | (root_holder_ ? HOLDER_BIT : 0));

        Move moves[MAX_MOVES];
        while (!todo.empty()) {
            Item cur = todo.back();
            todo.pop_back();
            if (cannot_be_mated(cur.p, cur.holder)) continue;
            int n = generate_moves(cur.p, moves);
            if (n == 0) {
                if (cur.holder && in_check(cur.p, 0)) { if (fp) std::fclose(fp); return 0; }
                continue;
            }
            if (!cur.holder) {
                for (int i = 0; i < n; ++i) {
                    Pos nxt = apply_move(cur.p, moves[i]);
                    u64 rk = pack_raw(nxt) | HOLDER_BIT;
                    if (add_raw(rk)) todo.push_back({nxt, true, !cur.white_turn});
                }
            } else {
                u32 id = find(make_key(cur.p, true));
                if (id == NONE || !(table_[id].key_flags & F_CHOICE)) { if (fp) std::fclose(fp); return 0; }
                u32 cid = table_[id].choice;
                if (cid == NONE) { if (fp) std::fclose(fp); return 0; }
                u64 target_ckey = table_[cid].key_flags & KEY_MASK;
                int match = -1;
                for (int i = 0; i < n; ++i) {
                    if (make_key(apply_move(cur.p, moves[i]), false) == target_ckey) { match = i; break; }
                }
                if (match < 0) { if (fp) std::fclose(fp); return 0; }
                if (fp) {
                    Pos wp = cur.white_turn ? cur.p : flip_pov(cur.p);
                    std::fprintf(fp, "%s %u %s\n", board_str(wp).c_str(), static_cast<unsigned>(wp.castle),
                        move_str(moves[match], cur.white_turn).c_str());
                }
                Pos nxt = apply_move(cur.p, moves[match]);
                u64 rk = pack_raw(nxt);
                if (add_raw(rk)) todo.push_back({nxt, false, !cur.white_turn});
            }
        }
        if (fp) std::fclose(fp);
        return count;
    }

    // Independent RAW-RULES ACYCLIC verifier for REFUTED (Opponent forced checkmate).
    u64 verify_refutation() const {
        if (get_status(table_[root_id_]) != ST_LOST) return 0;
        struct Entry { u64 key; u8 st; };
        std::vector<Entry> ht(1 << 16, {0, 0});
        u64 count = 0;
        auto lookup_or_set = [&](u64 rk, u8 new_st) -> u8 {
            if (new_st == 1 && (count + 1) * 2 > ht.size()) {
                std::vector<Entry> grown(ht.size() * 2, {0, 0});
                for (auto& e : ht) if (e.key) {
                    u64 j = mix(e.key) & (grown.size() - 1);
                    while (grown[j].key) j = (j + 1) & (grown.size() - 1);
                    grown[j] = e;
                }
                ht.swap(grown);
            }
            u64 j = mix(rk) & (ht.size() - 1);
            while (ht[j].key) {
                if (ht[j].key == rk) {
                    u8 old = ht[j].st;
                    if (new_st) ht[j].st = new_st;
                    return old;
                }
                j = (j + 1) & (ht.size() - 1);
            }
            if (new_st) { ht[j] = {rk, new_st}; ++count; }
            return 0;
        };

        struct VFrame { Pos p; bool holder; u64 rk; int next_i; int n; Move moves[MAX_MOVES]; };
        std::vector<VFrame> st;
        auto push_node = [&](const Pos& p, bool holder) -> int {
            u64 rk = pack_raw(p) | (holder ? HOLDER_BIT : 0);
            u8 prev = lookup_or_set(rk, 0);
            if (prev == 2) return 1;
            if (prev == 1) return -1;
            Move ms[MAX_MOVES];
            int n = generate_moves(p, ms);
            if (n == 0) {
                if (holder && in_check(p, 0)) { lookup_or_set(rk, 2); return 1; }
                return -1;
            }
            if (!holder) {
                u32 id = find(make_key(p, false));
                if (id == NONE || !(table_[id].key_flags & F_CHOICE)) return -1;
                u64 target_ckey = table_[table_[id].choice].key_flags & KEY_MASK;
                int match = -1;
                for (int i = 0; i < n; ++i) {
                    if (make_key(apply_move(p, ms[i]), true) == target_ckey) { match = i; break; }
                }
                if (match < 0) return -1;
                lookup_or_set(rk, 1);
                VFrame f{p, false, rk, 0, 1, {}};
                f.moves[0] = ms[match];
                st.push_back(f);
                return 0;
            } else {
                lookup_or_set(rk, 1);
                VFrame f{p, true, rk, 0, n, {}};
                std::memcpy(f.moves, ms, sizeof(Move) * n);
                st.push_back(f);
                return 0;
            }
        };

        if (push_node(root_pos_, root_holder_) < 0) return 0;
        while (!st.empty()) {
            VFrame& top = st.back();
            if (top.next_i < top.n) {
                Pos nxt = apply_move(top.p, top.moves[top.next_i++]);
                if (push_node(nxt, !top.holder) < 0) return 0;
            } else {
                lookup_or_set(top.rk, 2);
                st.pop_back();
            }
        }
        return count;
    }

    void print_summary(const char* label, Outcome outcome) const {
        static const char* const names[] = {"PROVEN (holder >= draw)", "REFUTED (opponent wins!)", "STOPPED"};
        double dt = std::max(1e-6, finished_ - started_);
        std::printf("%s: %s", label, names[outcome]);
        if (outcome == STOPPED) std::printf(" [%s]", stop_reason_.c_str());
        else if (root_holder_ || outcome == REFUTED) std::printf("  root_move=%s", chosen_root_move().c_str());
        std::printf("\n  time=%.2fs  stored=%llu  exp=%llu (%.0f kExp/s)  safe=%llu  lost=%llu\n",
            dt, (unsigned long long)stored_, (unsigned long long)expansions_,
            expansions_ / dt / 1000.0, (unsigned long long)safe_cnt_, (unsigned long long)lost_cnt_);
        std::printf("  max_depth=%llu  cycles=%llu  prov_hits=%llu  scc_promos=%llu (%llu nodes)  retries=%llu\n",
            (unsigned long long)max_depth_, (unsigned long long)cycle_hits_,
            (unsigned long long)prov_hits_, (unsigned long long)scc_promotions_,
            (unsigned long long)scc_nodes_promoted_, (unsigned long long)root_retries_);
    }

    void print_root_moves() const {
        Move ms[MAX_MOVES];
        int n = generate_moves(root_pos_, ms);
        std::printf("  root moves (root pn=%u dn=%u):\n", table_[root_id_].pn, table_[root_id_].dn);
        for (int i = 0; i < n; ++i) {
            Pos nxt = apply_move(root_pos_, ms[i]);
            u32 cid = find(make_key(nxt, !root_holder_));
            if (cid == NONE) {
                std::printf("    %-12s  [unvisited]\n", move_str(ms[i], root_white_).c_str());
            } else {
                const Slot& cs = table_[cid];
                static const char* st_s[4] = {"OPEN", "EXP ", "SAFE", "LOST"};
                std::printf("    %-12s  %s  pn=%-10u dn=%-10u%s\n",
                    move_str(ms[i], root_white_).c_str(), st_s[get_status(cs)], cs.pn, cs.dn,
                    ((table_[root_id_].key_flags & F_CHOICE) && table_[root_id_].choice == cid) ? "  <-- choice" : "");
            }
        }
    }

    void print_table_by_men() const {
        u64 tot[11]{}, sf[11]{}, ls[11]{};
        for (u64 i = 0; i < cap_; ++i) {
            if (!(table_[i].key_flags & F_USED)) continue;
            int m = std::popcount(static_cast<Mask>(table_[i].key_flags & FULL_BOARD));
            ++tot[m];
            Status st = get_status(table_[i]);
            if (st == ST_SAFE) ++sf[m];
            else if (st == ST_LOST) ++ls[m];
        }
        std::printf("  by men [total(safe/lost)]:");
        for (int m = 10; m >= 2; --m) {
            if (tot[m]) std::printf(" %d:%llu(%llu/%llu)", m, (unsigned long long)tot[m],
                (unsigned long long)sf[m], (unsigned long long)ls[m]);
        }
        std::printf("\n");
    }

private:
    HeuristicConfig cfg_;
    u64 cap_, mask_;
    Slot* table_;
    u64 stored_ = 0, expansions_ = 0, steps_ = 0, safe_cnt_ = 0, lost_cnt_ = 0;
    u64 scc_promotions_ = 0, scc_nodes_promoted_ = 0, prov_hits_ = 0, cycle_hits_ = 0, root_retries_ = 0;
    u64 max_depth_ = 0;
    double started_ = 0, deadline_ = 0, finished_ = 0, next_report_ = 0;
    bool progress_ = true;
    std::string stop_reason_;

    Pos root_pos_{};
    bool root_holder_ = true;
    bool root_white_ = true;
    u32 root_id_ = NONE;

    u32 global_epoch_ = 1;
    std::vector<u32> level_epoch_;
    std::vector<Frame> frames_;
    std::vector<ChildSlot> child_pool_;

    std::vector<u32> scc_comp_;
    std::vector<u32> scc_todo_;
    std::vector<u32> scc_vis_;
    std::vector<u32> scc_dirty_;

    inline bool prov_valid(const Slot& s, u16 cur_depth) const {
        if (!cfg_.use_prov || s.prov_epoch == 0) return false;
        return s.prov_max_rely < cur_depth && level_epoch_[s.prov_max_rely] == s.prov_epoch;
    }

    inline void mark_lost(u32 id) {
        Slot& s = table_[id];
        if (get_status(s) == ST_LOST) return;
        set_status(s, ST_LOST);
        s.pn = INF32;
        s.dn = 0;
        s.prov_epoch = 0;
        ++lost_cnt_;
    }

    inline void mark_safe(u32 id) {
        Slot& s = table_[id];
        if (get_status(s) == ST_SAFE) return;
        set_status(s, ST_SAFE);
        s.pn = 0;
        s.dn = INF32;
        s.prov_epoch = 0;
        ++safe_cnt_;
    }

    bool promote_closed_component(u32 start_id, u64 max_nodes) {
        if (get_status(table_[start_id]) == ST_SAFE) return true;
        scc_comp_.clear();
        scc_todo_.clear();
        scc_dirty_.clear();

        auto cleanup = [&]() {
            for (u32 slot_idx : scc_dirty_) scc_vis_[slot_idx] = NONE;
            scc_dirty_.clear();
        };

        auto add_vis = [&](u32 id) -> bool {
            if ((scc_comp_.size() + 1) * 2 > scc_vis_.size()) {
                std::vector<u32> grown(scc_vis_.size() * 2, NONE);
                scc_dirty_.clear();
                for (u32 x : scc_comp_) {
                    u64 j = mix(x) & (grown.size() - 1);
                    while (grown[j] != NONE) j = (j + 1) & (grown.size() - 1);
                    grown[j] = x;
                    scc_dirty_.push_back(static_cast<u32>(j));
                }
                scc_vis_.swap(grown);
            }
            u64 j = mix(id) & (scc_vis_.size() - 1);
            while (scc_vis_[j] != NONE) { if (scc_vis_[j] == id) return false; j = (j + 1) & (scc_vis_.size() - 1); }
            scc_vis_[j] = id;
            scc_dirty_.push_back(static_cast<u32>(j));
            scc_comp_.push_back(id);
            return true;
        };

        add_vis(start_id);
        scc_todo_.push_back(start_id);

        Move moves[MAX_MOVES];
        while (!scc_todo_.empty()) {
            if (max_nodes && scc_comp_.size() > max_nodes) { cleanup(); return false; }
            u32 u = scc_todo_.back();
            scc_todo_.pop_back();
            const Slot& su = table_[u];
            Status st = get_status(su);
            if (st == ST_SAFE) continue;
            if (st == ST_LOST || st == ST_OPEN) { cleanup(); return false; }
            if (is_holder(su)) {
                if (!(su.key_flags & F_CHOICE) || su.choice == NONE) { cleanup(); return false; }
                u32 v = su.choice;
                Status vst = get_status(table_[v]);
                if (vst == ST_SAFE) continue;
                if (vst == ST_LOST || vst == ST_OPEN) { cleanup(); return false; }
                if (add_vis(v)) scc_todo_.push_back(v);
            } else {
                Pos p = unpack(su.key_flags & (KEY_MASK ^ HOLDER_BIT));
                int n = generate_moves(p, moves);
                if (n == 0) continue;
                for (int i = 0; i < n; ++i) {
                    Pos nxt = apply_move(p, moves[i]);
                    u32 v = find(make_key(nxt, true));
                    if (v == NONE) { cleanup(); return false; }
                    Status vst = get_status(table_[v]);
                    if (vst == ST_SAFE) continue;
                    if (vst == ST_LOST || vst == ST_OPEN) { cleanup(); return false; }
                    if (add_vis(v)) scc_todo_.push_back(v);
                }
            }
        }
        cleanup();
        for (u32 u : scc_comp_) mark_safe(u);
        ++scc_promotions_;
        scc_nodes_promoted_ += scc_comp_.size();
        return true;
    }

    bool try_push(u32 id, u16 dep, u32 th_pn, u32 th_dn, Ret& out_ret) {
        if (dep > max_depth_) max_depth_ = dep;
        if (dep >= 60000) { stop_reason_ = "depth limit"; out_ret = {table_[id].pn, table_[id].dn, INF_DEP, 0, false}; return true; }
        Slot& s = table_[id];
        Status st = get_status(s);
        if (st == ST_SAFE) { out_ret = {0, INF32, INF_DEP, 0, true}; return true; }
        if (st == ST_LOST) { out_ret = {INF32, 0, INF_DEP, 0, false}; return true; }
        if (in_path(s)) {
            ++cycle_hits_;
            u16 anc = s.prov_max_rely;
            out_ret = {0, INF32, anc, anc, true};
            return true;
        }
        if (prov_valid(s, dep)) {
            ++prov_hits_;
            out_ret = {0, INF32, s.prov_min_rely, s.prov_max_rely, true};
            return true;
        }

        const bool holder = is_holder(s);
        Pos p = (dep == 0) ? root_pos_ : unpack(s.key_flags & (KEY_MASK ^ HOLDER_BIT));
        Move moves[MAX_MOVES];
        int n = generate_moves(p, moves);
        if (n == 0) {
            if (holder && in_check(p, 0)) {
                mark_lost(id);
                out_ret = {INF32, 0, INF_DEP, 0, false};
            } else {
                mark_safe(id);
                out_ret = {0, INF32, INF_DEP, 0, true};
            }
            return true;
        }

        // Optional single-move restriction at root OR node (for focused single-line feasibility probes)
        if (dep == 0 && holder && !cfg_.only_root_move.empty()) {
            int keep = -1;
            for (int i = 0; i < n; ++i) {
                if (move_str(moves[i], root_white_) == cfg_.only_root_move) { keep = i; break; }
            }
            if (keep >= 0) { moves[0] = moves[keep]; n = 1; }
        }

        if (st == ST_OPEN) {
            ++expansions_;
            set_status(s, ST_EXPANDED);
        }

        Pos cpos[MAX_MOVES];
        u64 ckeys[MAX_MOVES];
        for (int i = 0; i < n; ++i) {
            cpos[i] = apply_move(p, moves[i]);
            ckeys[i] = make_key(cpos[i], !holder);
            PREFETCH(&table_[mix(ckeys[i]) & mask_]);
        }

        const u32 pool_off = static_cast<u32>(child_pool_.size());
        for (int i = 0; i < n; ++i) {
            u64 k = ckeys[i];
            u64 idx = mix(k) & mask_;
            while (table_[idx].key_flags & F_USED) {
                if ((table_[idx].key_flags & KEY_MASK) == k) break;
                idx = (idx + 1) & mask_;
            }
            if (!(table_[idx].key_flags & F_USED)) {
                if (stored_ * 10 >= cap_ * 8) {
                    stop_reason_ = "table full";
                    child_pool_.resize(pool_off);
                    out_ret = {s.pn, s.dn, INF_DEP, 0, false};
                    return true;
                }
                Slot& cs = table_[idx];
                cs.key_flags = k | F_USED;
                cs.choice = NONE;
                cs.prov_epoch = 0;
                cs.prov_max_rely = 0;
                cs.prov_min_rely = INF_DEP;
                ++stored_;
                if (cannot_be_mated(cpos[i], !holder)) {
                    set_status(cs, ST_SAFE);
                    cs.pn = 0; cs.dn = INF32;
                    ++safe_cnt_;
                } else {
                    set_status(cs, ST_OPEN);
                    heuristic_eval(cpos[i], !holder, cfg_, cs.pn, cs.dn);
                }
            }
            child_pool_.push_back({static_cast<u32>(idx), INF_DEP, 0, 0});
        }

        if (level_epoch_.size() <= dep) level_epoch_.resize(dep + 1, 0);
        level_epoch_[dep] = ++global_epoch_;
        Frame f{};
        f.id = id;
        f.dep = dep;
        f.n_children = static_cast<u16>(n);
        f.th_pn = th_pn;
        f.th_dn = th_dn;
        f.pool_off = pool_off;
        f.saved_prov_max = s.prov_max_rely;
        f.saved_prov_ep = s.prov_epoch;
        f.last_choice = -1;
        f.active_child = -1;
        f.holder = holder;

        s.key_flags |= F_IN_PATH;
        s.prov_max_rely = dep;
        frames_.push_back(f);
        return false;
    }

    void pop_frame(const Frame& f) {
        Slot& s = table_[f.id];
        s.key_flags &= ~F_IN_PATH;
        s.prov_max_rely = f.saved_prov_max;
        s.prov_epoch = f.saved_prov_ep;
        child_pool_.resize(f.pool_off);
        frames_.pop_back();
    }

    Ret run_iterative_search(u32 start_id) {
        frames_.clear();
        child_pool_.clear();
        Ret ret{};
        bool have_ret = try_push(start_id, 0, INF32, INF32, ret);

        while (!frames_.empty() && stop_reason_.empty()) {
            if ((++steps_ & 4095) == 0) {
                double t = now_sec();
                if (t >= deadline_) { stop_reason_ = "time budget"; break; }
                if (progress_ && t >= next_report_) {
                    double dt = t - started_;
                    std::fprintf(stderr, "  t=%5.1fs  stored=%9llu  exp=%9llu (%.0fk/s)  safe=%7llu  lost=%7llu  dep=%zu\n",
                        dt, (unsigned long long)stored_, (unsigned long long)expansions_, expansions_ / dt / 1000.0,
                        (unsigned long long)safe_cnt_, (unsigned long long)lost_cnt_, frames_.size());
                    next_report_ = t + 2.0;
                }
            }

            Frame& f = frames_.back();
            if (have_ret) {
                have_ret = false;
                const int idx = f.active_child;
                ChildSlot& cslot = child_pool_[f.pool_off + idx];
                const u32 cid = cslot.id;
                if (ret.closed) {
                    if (get_status(table_[cid]) != ST_SAFE) {
                        cslot.closed = 1;
                        cslot.min_r = ret.min_rely;
                        cslot.max_r = ret.max_rely;
                    }
                } else if (get_status(table_[cid]) != ST_LOST &&
                           table_[cid].pn == f.child_old_pn && table_[cid].dn == f.child_old_dn) {
                    if (f.holder) {
                        if (table_[cid].pn < MAX_FINITE32) table_[cid].pn = add_sat(f.child_old_pn, 1);
                    } else {
                        if (table_[cid].dn < MAX_FINITE32) table_[cid].dn = add_sat(f.child_old_dn, 1);
                    }
                }
                f.active_child = -1;
            }

            const int n = f.n_children;
            const u32 off = f.pool_off;
            u32 cpn[MAX_MOVES], cdn[MAX_MOVES];
            u16 cmin_r[MAX_MOVES], cmax_r[MAX_MOVES];
            bool c_perm_safe[MAX_MOVES], c_perm_lost[MAX_MOVES], c_closed[MAX_MOVES];

            for (int i = 0; i < n; ++i) {
                const ChildSlot& cs_rec = child_pool_[off + i];
                const Slot& cs = table_[cs_rec.id];
                Status cst = get_status(cs);
                c_perm_safe[i] = (cst == ST_SAFE);
                c_perm_lost[i] = (cst == ST_LOST);
                if (cst == ST_SAFE) {
                    cpn[i] = 0; cdn[i] = INF32; cmin_r[i] = INF_DEP; cmax_r[i] = 0; c_closed[i] = true;
                } else if (cst == ST_LOST) {
                    cpn[i] = INF32; cdn[i] = 0; cmin_r[i] = INF_DEP; cmax_r[i] = 0; c_closed[i] = false;
                } else if (in_path(cs)) {
                    ++cycle_hits_;
                    cpn[i] = 0; cdn[i] = INF32; cmin_r[i] = cs.prov_max_rely; cmax_r[i] = cs.prov_max_rely; c_closed[i] = true;
                } else if (cs_rec.closed) {
                    cpn[i] = 0; cdn[i] = INF32; cmin_r[i] = cs_rec.min_r; cmax_r[i] = cs_rec.max_r; c_closed[i] = true;
                } else if (prov_valid(cs, static_cast<u16>(f.dep + 1))) {
                    ++prov_hits_;
                    cpn[i] = 0; cdn[i] = INF32; cmin_r[i] = cs.prov_min_rely; cmax_r[i] = cs.prov_max_rely; c_closed[i] = true;
                } else {
                    cpn[i] = std::max<u32>(1u, cs.pn);
                    cdn[i] = std::max<u32>(1u, cs.dn);
                    cmin_r[i] = INF_DEP; cmax_r[i] = 0; c_closed[i] = false;
                }
            }

            Slot& s = table_[f.id];

            if (f.holder) {
                int best = -1;
                u32 pn1 = INF32, pn2 = INF32;
                u64 sum_dn = 0;
                u32 max_dn = 0;
                int non_lost = 0;
                bool all_perm_lost = true;
                int perm_safe_i = -1;
                int closed_i = -1;

                for (int i = 0; i < n; ++i) {
                    if (!c_perm_lost[i]) all_perm_lost = false;
                    if (c_perm_safe[i]) { perm_safe_i = i; break; }
                    if (c_closed[i]) {
                        if (closed_i < 0 || cmin_r[i] > cmin_r[closed_i]) closed_i = i;
                    }
                    if (!c_perm_lost[i]) {
                        ++non_lost;
                        sum_dn += cdn[i];
                        if (cdn[i] > max_dn) max_dn = cdn[i];
                    }
                    bool better = (cpn[i] < pn1);
                    if (!better && cpn[i] == pn1 && best >= 0) {
                        if (cdn[i] != cdn[best]) better = (cdn[i] > cdn[best]);
                        else if ((s.key_flags & F_CHOICE) && child_pool_[off + i].id == s.choice) better = true;
                    }
                    if (better) {
                        pn2 = pn1; pn1 = cpn[i]; best = i;
                    } else if (cpn[i] < pn2) {
                        pn2 = cpn[i];
                    }
                }

                if (perm_safe_i >= 0) {
                    u32 fid = f.id;
                    s.choice = child_pool_[off + perm_safe_i].id;
                    s.key_flags |= F_CHOICE;
                    pop_frame(f);
                    mark_safe(fid);
                    ret = {0, INF32, INF_DEP, 0, true};
                    have_ret = true;
                    continue;
                }
                if (all_perm_lost) {
                    u32 fid = f.id;
                    pop_frame(f);
                    mark_lost(fid);
                    ret = {INF32, 0, INF_DEP, 0, false};
                    have_ret = true;
                    continue;
                }
                if (closed_i >= 0) {
                    u32 fid = f.id;
                    u16 dep = f.dep;
                    s.choice = child_pool_[off + closed_i].id;
                    s.key_flags |= F_CHOICE;
                    u16 min_r = cmin_r[closed_i];
                    u16 max_r = cmax_r[closed_i];
                    pop_frame(f);
                    if (min_r >= dep) {
                        if (cfg_.promote_scc && promote_closed_component(fid, dep == 0 ? 0 : cfg_.max_scc_check)) {
                            ret = {0, INF32, INF_DEP, 0, true};
                            have_ret = true;
                            continue;
                        }
                        if (dep == 0) {
                            ret = {0, INF32, INF_DEP, 0, true};
                            have_ret = true;
                            continue;
                        }
                    }
                    u16 adj_max_r = (dep > 0 && max_r >= dep) ? static_cast<u16>(dep - 1) : max_r;
                    if (cfg_.use_prov && dep > 0 && adj_max_r < dep) {
                        table_[fid].prov_min_rely = min_r;
                        table_[fid].prov_max_rely = adj_max_r;
                        table_[fid].prov_epoch = level_epoch_[adj_max_r];
                    }
                    ret = {0, INF32, min_r, adj_max_r, true};
                    have_ret = true;
                    continue;
                }

                u32 agg_dn = dag_agg(sum_dn, max_dn, non_lost, cfg_.damp_k);
                if (pn1 >= f.th_pn || agg_dn >= f.th_dn) {
                    u32 fid = f.id;
                    pop_frame(f);
                    table_[fid].pn = std::min(MAX_FINITE32, std::max<u32>(1u, pn1));
                    table_[fid].dn = std::min(MAX_FINITE32, std::max<u32>(1u, agg_dn));
                    ret = {table_[fid].pn, table_[fid].dn, INF_DEP, 0, false};
                    have_ret = true;
                    continue;
                }

                if (f.last_choice != best) {
                    f.last_choice = static_cast<int16_t>(best);
                    level_epoch_[f.dep] = ++global_epoch_;
                    s.choice = child_pool_[off + best].id;
                    s.key_flags |= F_CHOICE;
                }

                u32 pn2_scaled = scale_th(pn2, cfg_.eps_shift);
                if (cfg_.or_mult > 1 && pn2 < MAX_FINITE32) {
                    u64 m = u64{pn2} * static_cast<u64>(cfg_.or_mult);
                    u32 m32 = m >= MAX_FINITE32 ? MAX_FINITE32 : static_cast<u32>(m);
                    if (m32 > pn2_scaled) pn2_scaled = m32;
                }
                u32 child_th_pn = std::min(f.th_pn, pn2_scaled);
                if (child_th_pn <= cpn[best]) child_th_pn = std::min(f.th_pn, add_sat(cpn[best], 1));
                u32 child_th_dn = child_agg_threshold(f.th_dn, agg_dn, cdn[best]);

                u32 cid = child_pool_[off + best].id;
                f.active_child = static_cast<int16_t>(best);
                f.child_old_pn = table_[cid].pn;
                f.child_old_dn = table_[cid].dn;
                u16 next_dep = static_cast<u16>(f.dep + 1);
                have_ret = try_push(cid, next_dep, child_th_pn, child_th_dn, ret);
            } else {
                int perm_lost_i = -1;
                bool all_perm_safe = true;
                bool all_closed = true;
                u16 min_r = INF_DEP;
                u16 max_r = 0;

                int best = -1;
                u32 dn1 = INF32, dn2 = INF32;
                u64 sum_pn = 0;
                u32 max_pn = 0;
                int open_cnt = 0;

                for (int i = 0; i < n; ++i) {
                    if (c_perm_lost[i]) { perm_lost_i = i; break; }
                    if (!c_perm_safe[i]) all_perm_safe = false;
                    if (c_closed[i]) {
                        if (!c_perm_safe[i]) {
                            if (cmin_r[i] < min_r) min_r = cmin_r[i];
                            if (cmax_r[i] > max_r) max_r = cmax_r[i];
                        }
                        continue;
                    }
                    all_closed = false;
                    ++open_cnt;
                    sum_pn += cpn[i];
                    if (cpn[i] > max_pn) max_pn = cpn[i];
                    if (cdn[i] < dn1 || (cdn[i] == dn1 && best >= 0 && cpn[i] < cpn[best])) {
                        dn2 = dn1; dn1 = cdn[i]; best = i;
                    } else if (cdn[i] < dn2) {
                        dn2 = cdn[i];
                    }
                }

                if (perm_lost_i >= 0) {
                    u32 fid = f.id;
                    s.choice = child_pool_[off + perm_lost_i].id;
                    s.key_flags |= F_CHOICE;
                    pop_frame(f);
                    mark_lost(fid);
                    ret = {INF32, 0, INF_DEP, 0, false};
                    have_ret = true;
                    continue;
                }
                if (all_perm_safe) {
                    u32 fid = f.id;
                    pop_frame(f);
                    mark_safe(fid);
                    ret = {0, INF32, INF_DEP, 0, true};
                    have_ret = true;
                    continue;
                }
                if (all_closed) {
                    u32 fid = f.id;
                    u16 dep = f.dep;
                    pop_frame(f);
                    if (min_r >= dep) {
                        if (cfg_.promote_scc && promote_closed_component(fid, dep == 0 ? 0 : cfg_.max_scc_check)) {
                            ret = {0, INF32, INF_DEP, 0, true};
                            have_ret = true;
                            continue;
                        }
                        if (dep == 0) {
                            ret = {0, INF32, INF_DEP, 0, true};
                            have_ret = true;
                            continue;
                        }
                    }
                    u16 adj_max_r = (dep > 0 && max_r >= dep) ? static_cast<u16>(dep - 1) : max_r;
                    if (cfg_.use_prov && dep > 0 && adj_max_r < dep) {
                        table_[fid].prov_min_rely = min_r;
                        table_[fid].prov_max_rely = adj_max_r;
                        table_[fid].prov_epoch = level_epoch_[adj_max_r];
                    }
                    ret = {0, INF32, min_r, adj_max_r, true};
                    have_ret = true;
                    continue;
                }

                u32 agg_pn = dag_agg(sum_pn, max_pn, open_cnt, cfg_.damp_k);
                if (agg_pn >= f.th_pn || dn1 >= f.th_dn) {
                    u32 fid = f.id;
                    pop_frame(f);
                    table_[fid].pn = std::min(MAX_FINITE32, std::max<u32>(1u, agg_pn));
                    table_[fid].dn = std::min(MAX_FINITE32, std::max<u32>(1u, dn1));
                    ret = {table_[fid].pn, table_[fid].dn, INF_DEP, 0, false};
                    have_ret = true;
                    continue;
                }

                u32 child_th_pn = child_agg_threshold(f.th_pn, agg_pn, cpn[best]);
                u32 child_th_dn = std::min(f.th_dn, scale_th(dn2, cfg_.eps_shift));
                if (child_th_dn <= cdn[best]) child_th_dn = std::min(f.th_dn, add_sat(cdn[best], 1));

                u32 cid = child_pool_[off + best].id;
                f.active_child = static_cast<int16_t>(best);
                f.child_old_pn = table_[cid].pn;
                f.child_old_dn = table_[cid].dn;
                u16 next_dep = static_cast<u16>(f.dep + 1);
                have_ret = try_push(cid, next_dep, child_th_pn, child_th_dn, ret);
            }
        }

        while (!frames_.empty()) pop_frame(frames_.back());
        return ret;
    }
};

} // namespace

int main(int argc, char** argv) {
    std::string board = "KNBR/P.../..../...p/rbnk";
    std::string castle = "wb";
    std::string claim = "both";
    int turn = 0;
    double seconds = 30.0;
    int log2_cap = 24;
    bool progress = true;
    HeuristicConfig cfg{};

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto next_s = [&]() -> std::string { return (i + 1 < argc) ? argv[++i] : ""; };
        if (a == "--board") board = next_s();
        else if (a == "--castle" || a == "--castling") castle = next_s();
        else if (a == "--turn") turn = (next_s() == "black") ? 1 : 0;
        else if (a == "--claim") claim = next_s();
        else if (a == "--seconds") seconds = std::atof(next_s().c_str());
        else if (a == "--log2") log2_cap = std::atoi(next_s().c_str());
        else if (a == "--progress") progress = (std::atoi(next_s().c_str()) != 0);
        else if (a == "--mode") cfg.mode = std::atoi(next_s().c_str());
        else if (a == "--damp") cfg.damp_k = std::atoi(next_s().c_str());
        else if (a == "--eps") cfg.eps_shift = std::atoi(next_s().c_str());
        else if (a == "--or-mult") cfg.or_mult = std::atoi(next_s().c_str());
        else if (a == "--sym") cfg.use_sym = (std::atoi(next_s().c_str()) != 0);
        else if (a == "--scc") cfg.promote_scc = (std::atoi(next_s().c_str()) != 0);
        else if (a == "--prov") cfg.use_prov = (std::atoi(next_s().c_str()) != 0);
        else if (a == "--root-move") cfg.only_root_move = next_s();
        else if (a == "--save-proof") cfg.save_proof = next_s();
    }

    Pos root{};
    if (!parse_board(board, castle, turn, root)) {
        std::fprintf(stderr, "invalid board: %s\n", board.c_str());
        return 2;
    }

    std::printf("AO* board=%s castle=%s turn=%s table=2^%d (%.0f MB) budget=%.1fs mode=%d damp=%d or_mult=%d eps=%d sym=%d%s%s\n",
        board.c_str(), castle.c_str(), turn == 0 ? "white" : "black",
        log2_cap, static_cast<double>(u64{sizeof(AOSolver::Slot)} << log2_cap) / 1048576.0,
        seconds, cfg.mode, cfg.damp_k, cfg.or_mult, cfg.eps_shift, cfg.use_sym,
        cfg.only_root_move.empty() ? "" : " root_move=", cfg.only_root_move.c_str());
    std::fflush(stdout);

    struct ClaimSpec { const char* opt; const char* label; bool holder_first; };
    const ClaimSpec claims[2] = {
        {"first",  "Claim 1: First-to-move never loses",  true},
        {"second", "Claim 2: Second-to-move never loses", false}
    };

    int proven = 0, refuted = 0;
    for (const auto& c : claims) {
        if (claim != "both" && claim != c.opt) continue;
        AOSolver solver(log2_cap, cfg);
        auto out = solver.solve(root, c.holder_first, turn == 0, seconds, progress);
        solver.print_summary(c.label, out);
        if (out == AOSolver::PROVEN) {
            u64 raw_size = solver.verify_safe(cfg.save_proof);
            std::printf("  RAW VERIFY (safety): %s  raw_proof_positions=%llu\n",
                raw_size ? "VALID" : "INVALID!!!", (unsigned long long)raw_size);
            if (!raw_size) return 3;
            ++proven;
        } else if (out == AOSolver::REFUTED) {
            u64 raw_size = solver.verify_refutation();
            std::printf("  RAW VERIFY (acyclic mate): %s  raw_proof_positions=%llu\n",
                raw_size ? "VALID" : "INVALID!!!", (unsigned long long)raw_size);
            if (!raw_size) return 3;
            ++refuted;
            break;
        } else {
            solver.print_root_moves();
            solver.print_table_by_men();
        }
        std::fflush(stdout);
    }

    if (claim == "both") {
        if (proven == 2) std::printf("FINAL RESULT: DRAW PROVEN (independently verified)\n");
        else if (refuted > 0) std::printf("FINAL RESULT: DECISIVE WIN PROVEN (independently verified)\n");
        else std::printf("FINAL RESULT: UNRESOLVED\n");
    }
    return 0;
}
