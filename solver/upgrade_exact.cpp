// Top-Down Exact-Outcome Weak-Solution Upgrader for 4x5 Microchess.
//
// Upgrades verified >=DRAW weak-solve certificates (Claim 1 and all 11 Claim 2 branches)
// into a 100% mathematically proven EXACT-OUTCOME (WIN / DRAW / LOSS + DTM) weak solution:
//   - Accelerated by the verified <=5-piece WDL+DTM tablebase (microchess_tb5.bin).
//   - Shares a lock-free global proven state table (SharedProvenTable) across all threads and claims.
//   - Pre-seeds Human-safety (DRAW) knowledge for FREE from all 12 existing verified certificates.
//   - Prunes every human blunder as soon as AI_WIN is proven, replacing its old draw subtree with a
//     compact, strictly acyclic forced-mate DAG (shared in exact_ai_wins.bin).
//   - Saves complete third-party-auditable witnesses:
//       * exact_ai_wins.bin          : canonical >=6-men AI winning policy + DTM
//       * exact_human_safe.bin       : canonical >=6-men Human draw-holding witness moves
//       * exact_claim1_white.bin     : raw >=6-men AI draw policy for Claim 1
//       * exact_claim2_after_*.bin   : raw >=6-men AI draw policy for each Claim 2 branch
//   - Supports full checkpoint/resume: re-running skips already-completed claims and reloads
//     exact_ai_wins.bin + exact_human_safe.bin automatically.

#include "game.hpp"
#include "tb_lookup.hpp"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <mutex>
#include <queue>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#if defined(_MSC_VER)
#include <intrin.h>
#define PREFETCH(p) _mm_prefetch(reinterpret_cast<const char*>(p), _MM_HINT_T0)
#else
#define PREFETCH(p) __builtin_prefetch(p)
#endif

namespace {
using namespace mc;
namespace fs = std::filesystem;

constexpr u32 INF32        = 0x3FFFFFFFu;
constexpr u32 MAX_FINITE32 = 0x3FFFFFFEu;
constexpr u32 NONE         = 0xFFFFFFFFu;
constexpr u16 INF_DEP      = 0xFFFFu;
constexpr u64 KEY53_MASK   = (u64{1} << 53) - 1;
constexpr u64 KEY54_MASK   = (u64{1} << 54) - 1;
constexpr u64 HOLDER_BIT   = u64{1} << 53;

constexpr int MAT_VAL[6] = {0, 1, 3, 3, 5, 0};

inline double now_sec() {
    using namespace std::chrono;
    return duration<double>(steady_clock::now().time_since_epoch()).count();
}

inline u64 mix64(u64 x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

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

inline u32 dag_agg(u64 sum_v, u32 max_v, int unsolved_cnt) {
    if (sum_v >= INF32 || max_v >= INF32) return INF32;
    if (unsolved_cnt <= 0) return 0;
    if (unsolved_cnt == 1) return static_cast<u32>(std::min<u64>(MAX_FINITE32, sum_v));
    return add_sat(max_v, static_cast<u32>(unsolved_cnt - 1));
}

inline u32 child_agg_threshold(u32 th_parent, u32 cur_agg, u32 child_val) {
    if (th_parent >= INF32) return INF32;
    if (th_parent <= cur_agg) return add_sat(child_val, 1);
    u32 slack = th_parent - cur_agg;
    return std::min(th_parent, add_sat(child_val, slack));
}

inline int side_material(const Pos& p, int side) {
    return MAT_VAL[PAWN]   * std::popcount(p.bb[side][PAWN])
         + MAT_VAL[KNIGHT] * std::popcount(p.bb[side][KNIGHT])
         + MAT_VAL[BISHOP] * std::popcount(p.bb[side][BISHOP])
         + MAT_VAL[ROOK]   * std::popcount(p.bb[side][ROOK]);
}

inline void heuristic_mode6(const Pos& p, bool holder_to_move, u32& h_pn, u32& h_dn) {
    const int hold = holder_to_move ? 0 : 1;
    const int opp = 1 - hold;
    const int hold_mat = side_material(p, hold);
    const int opp_mat  = side_material(p, opp);
    const int deficit  = std::max(0, opp_mat - hold_mat);
    const bool mover_in_check = in_check(p, 0);
    const bool hold_in_check  = holder_to_move && mover_in_check;
    const bool opp_in_check   = !holder_to_move && mover_in_check;

    int pn = 1 + (opp_mat + 1) / 2 + deficit * 3;
    if (hold_in_check) pn += 4;
    if (opp_in_check) pn = 1;
    int dn = 4 + hold_mat - opp_mat / 2;
    if (hold_in_check) dn = 1;
    if (opp_in_check) dn += 5;
    h_pn = static_cast<u32>(std::clamp(pn, 1, 100));
    h_dn = static_cast<u32>(std::clamp(dn, 1, 100));
}

inline u16 mirror_move_enc(u16 enc) {
    u8 from = static_cast<u8>((enc & 31u) ^ 3u);
    u8 to   = static_cast<u8>(((enc >> 5) & 31u) ^ 3u);
    return static_cast<u16>(from | (to << 5) | (enc & ~0x3FFu));
}

inline bool find_move_by_enc(const Pos& p, u16 enc, Move& out) {
    Move ms[MAX_MOVES];
    int n = generate_moves(p, ms);
    for (int i = 0; i < n; ++i) {
        if (ms[i].encode() == enc) { out = ms[i]; return true; }
    }
    return false;
}

inline bool find_move_by_str(const Pos& p, bool white_turn, const std::string& want, Move& out) {
    Move ms[MAX_MOVES];
    int n = generate_moves(p, ms);
    for (int i = 0; i < n; ++i) {
        if (move_str(ms[i], white_turn) == want) { out = ms[i]; return true; }
    }
    return false;
}

// ============================================================================
// Lock-Free Shared Proven State Table (54-bit canonical key -> SAFE / LOST)
// ============================================================================
class SharedProvenTable {
public:
    static constexpr u8 UNK  = 0;
    static constexpr u8 SAFE = 1;
    static constexpr u8 LOST = 2;

    explicit SharedProvenTable(int log2_cap = 25)
        : cap_(u64{1} << log2_cap), mask_(cap_ - 1), table_(cap_) {
        for (u64 i = 0; i < cap_; ++i) table_[i].store(0, std::memory_order_relaxed);
    }

    inline u8 lookup(u64 key54) const {
        u64 i = mix64(key54) & mask_;
        for (int probe = 0; probe < 128; ++probe) {
            u64 v = table_[i].load(std::memory_order_relaxed);
            if (v == 0) return UNK;
            if ((v & KEY54_MASK) == key54) return static_cast<u8>(v >> 54);
            i = (i + 1) & mask_;
        }
        return UNK;
    }

    inline bool insert(u64 key54, u8 st) {
        if (count_.load(std::memory_order_relaxed) * 10 >= cap_ * 7) return false;
        u64 val = (key54 & KEY54_MASK) | (u64{st} << 54);
        u64 i = mix64(key54) & mask_;
        for (int probe = 0; probe < 128; ++probe) {
            u64 cur = table_[i].load(std::memory_order_relaxed);
            if (cur == 0) {
                if (table_[i].compare_exchange_strong(cur, val, std::memory_order_relaxed)) {
                    count_.fetch_add(1, std::memory_order_relaxed);
                    return true;
                }
                // Lost race: fall through to check cur
            }
            if ((cur & KEY54_MASK) == key54) {
                u8 prev = static_cast<u8>(cur >> 54);
                if (prev != st) {
                    std::fprintf(stderr, "FATAL: Contradiction in SharedProvenTable! key=%llx prev=%d new=%d\n",
                        (unsigned long long)key54, (int)prev, (int)st);
                    std::exit(9);
                }
                return false;
            }
            i = (i + 1) & mask_;
        }
        return false;
    }

    u64 size() const { return count_.load(std::memory_order_relaxed); }

private:
    u64 cap_;
    u64 mask_;
    std::vector<std::atomic<u64>> table_;
    std::atomic<u64> count_{0};
};

// ============================================================================
// Persistent Global Exact Knowledge (Mutex-Protected Commit Store)
// ============================================================================
struct GlobalKnowledge {
    std::mutex mu;
    SharedProvenTable proven;
    // Canonical >=6-men (or castle!=0) AI-to-move winning move (mover forces mate!)
    std::unordered_map<u64, u16> ai_win_move;
    std::unordered_map<u64, u16> ai_win_dtm;
    // Canonical >=6-men (or castle!=0) Holder-to-move safety witness move (mover >= Draw!)
    std::unordered_map<u64, u16> human_safe_move;

    explicit GlobalKnowledge(int proven_log2 = 25) : proven(proven_log2) {
        ai_win_move.reserve(1 << 18);
        human_safe_move.reserve(1 << 20);
    }

    bool save_binary(const std::string& wins_path, const std::string& safe_path) {
        std::lock_guard<std::mutex> lk(mu);
        {
            std::ofstream f(wins_path, std::ios::binary);
            if (!f) return false;
            const char magic[8] = {'M','C','W','I','N','1','\0','\0'};
            u64 n = ai_win_move.size();
            f.write(magic, 8);
            f.write(reinterpret_cast<const char*>(&n), 8);
            for (const auto& kv : ai_win_move) {
                u64 k = kv.first;
                u16 mv = kv.second;
                u16 d = 0;
                auto it = ai_win_dtm.find(k);
                if (it != ai_win_dtm.end()) d = it->second;
                f.write(reinterpret_cast<const char*>(&k), 8);
                f.write(reinterpret_cast<const char*>(&mv), 2);
                f.write(reinterpret_cast<const char*>(&d), 2);
            }
            if (!f.good()) return false;
        }
        {
            std::ofstream f(safe_path, std::ios::binary);
            if (!f) return false;
            const char magic[8] = {'M','C','S','A','F','1','\0','\0'};
            u64 n = human_safe_move.size();
            f.write(magic, 8);
            f.write(reinterpret_cast<const char*>(&n), 8);
            for (const auto& kv : human_safe_move) {
                u64 k = kv.first;
                u16 mv = kv.second;
                f.write(reinterpret_cast<const char*>(&k), 8);
                f.write(reinterpret_cast<const char*>(&mv), 2);
            }
            if (!f.good()) return false;
        }
        return true;
    }

    void load_binary_if_exists(const std::string& wins_path, const std::string& safe_path) {
        std::lock_guard<std::mutex> lk(mu);
        if (fs::exists(wins_path)) {
            std::ifstream f(wins_path, std::ios::binary);
            char magic[8]{};
            u64 n = 0;
            f.read(magic, 8);
            f.read(reinterpret_cast<char*>(&n), 8);
            if (f && std::memcmp(magic, "MCWIN1\0\0", 8) == 0) {
                for (u64 i = 0; i < n; ++i) {
                    u64 k = 0; u16 mv = 0, d = 0;
                    f.read(reinterpret_cast<char*>(&k), 8);
                    f.read(reinterpret_cast<char*>(&mv), 2);
                    f.read(reinterpret_cast<char*>(&d), 2);
                    ai_win_move[k] = mv;
                    if (d) ai_win_dtm[k] = d;
                    proven.insert(k, SharedProvenTable::LOST); // Opponent(AI) wins => Holder LOST!
                }
                std::printf("  Resumed %llu exact AI_WIN states from %s\n",
                    (unsigned long long)n, wins_path.c_str());
            }
        }
        if (fs::exists(safe_path)) {
            std::ifstream f(safe_path, std::ios::binary);
            char magic[8]{};
            u64 n = 0;
            f.read(magic, 8);
            f.read(reinterpret_cast<char*>(&n), 8);
            if (f && std::memcmp(magic, "MCSAF1\0\0", 8) == 0) {
                for (u64 i = 0; i < n; ++i) {
                    u64 k = 0; u16 mv = 0;
                    f.read(reinterpret_cast<char*>(&k), 8);
                    f.read(reinterpret_cast<char*>(&mv), 2);
                    human_safe_move[k] = mv;
                    proven.insert(k | HOLDER_BIT, SharedProvenTable::SAFE);
                    // Also mark the target opponent-to-move state as SAFE!
                    Pos hp = unpack(k);
                    Move m{};
                    if (find_move_by_enc(hp, mv, m)) {
                        Pos op = apply_move(hp, m);
                        proven.insert(pack_canonical(op), SharedProvenTable::SAFE);
                    }
                }
                std::printf("  Resumed %llu exact Human-SAFE witness states from %s\n",
                    (unsigned long long)n, safe_path.c_str());
            }
        }
    }
};

// ============================================================================
// TB5-Accelerated Best-First Cyclic AO* Worker (Reusable Dirty-Reset TT)
// ============================================================================
class FastAOWorker {
public:
    enum Outcome { PROVEN, REFUTED, STOPPED };
    enum Status : u8 { ST_OPEN = 0, ST_EXPANDED = 1, ST_SAFE = 2, ST_LOST = 3 };

    struct alignas(32) Slot {
        u64 key_flags;
        u32 pn;
        u32 dn;
        u32 choice;
        u32 prov_epoch;
        u16 prov_max_rely;
        u16 prov_min_rely;
        u32 pad;
    };
    static_assert(sizeof(Slot) == 32);

    static constexpr u64 ST_SHIFT  = 54;
    static constexpr u64 ST_MASK   = u64{3} << ST_SHIFT;
    static constexpr u64 F_CHOICE  = u64{1} << 56;
    static constexpr u64 F_IN_PATH = u64{1} << 57;
    static constexpr u64 F_USED    = u64{1} << 58;

    FastAOWorker(int log2_cap, const Tablebase5& tb, const SharedProvenTable& shared)
        : tb_(tb), shared_(shared), cap_(u64{1} << log2_cap), mask_(cap_ - 1) {
        table_ = static_cast<Slot*>(std::calloc(cap_, sizeof(Slot)));
        if (!table_) {
            std::fprintf(stderr, "OOM allocating worker TT 2^%d\n", log2_cap);
            std::exit(2);
        }
        dirty_.reserve(1 << 16);
        level_epoch_.reserve(2048);
        frames_.reserve(1024);
        child_pool_.reserve(8192);
        scc_vis_.assign(1 << 14, NONE);
    }
    ~FastAOWorker() { std::free(table_); }

    void reset() {
        if (dirty_.size() * 4 > cap_) {
            std::memset(table_, 0, cap_ * sizeof(Slot));
        } else {
            for (u32 idx : dirty_) table_[idx].key_flags = 0;
        }
        dirty_.clear();
        stored_ = 0;
        expansions_ = 0;
        global_epoch_ = 0;
        steps_ = 0;
        stop_reason_.clear();
    }

    static inline Status get_status(const Slot& s) { return static_cast<Status>((s.key_flags >> ST_SHIFT) & 3u); }
    static inline void set_status(Slot& s, Status st) { s.key_flags = (s.key_flags & ~ST_MASK) | (u64{st} << ST_SHIFT); }
    static inline bool is_holder(const Slot& s) { return (s.key_flags & HOLDER_BIT) != 0; }
    static inline bool in_path(const Slot& s) { return (s.key_flags & F_IN_PATH) != 0; }

    static inline u64 make_key(const Pos& p, bool holder_to_move) {
        return pack_canonical(p) | (holder_to_move ? HOLDER_BIT : 0);
    }

    u32 find(u64 key) const {
        u64 i = mix64(key) & mask_;
        while (table_[i].key_flags & F_USED) {
            if ((table_[i].key_flags & KEY54_MASK) == key) return static_cast<u32>(i);
            i = (i + 1) & mask_;
        }
        return NONE;
    }

    // Classify a new node via TB5, SharedProvenTable, cannot_be_mated, or heuristic.
    inline void init_slot(Slot& s, u64 key, const Pos& p, bool holder) {
        s.key_flags = key | F_USED;
        s.choice = NONE;
        s.prov_epoch = 0;
        s.prov_max_rely = 0;
        s.prov_min_rely = INF_DEP;
        ++stored_;

        // 1. Exact <=max_men TB terminal!
        if (p.castle == 0 && p.men() <= tb_.max_men) {
            u8 tv = tb_.probe(p);
            if (tv != TB_ILLEGAL) {
                bool safe = tb_is_draw(tv) || (holder ? tb_is_win(tv) : tb_is_loss(tv));
                if (safe) {
                    set_status(s, ST_SAFE); s.pn = 0; s.dn = INF32;
                } else {
                    set_status(s, ST_LOST); s.pn = INF32; s.dn = 0;
                }
                return;
            }
        }
        // 2. Insufficient mating material
        if (cannot_be_mated(p, holder)) {
            set_status(s, ST_SAFE); s.pn = 0; s.dn = INF32;
            return;
        }
        // 3. Global lock-free proven table!
        u8 gs = shared_.lookup(key);
        if (gs == SharedProvenTable::SAFE) {
            set_status(s, ST_SAFE); s.pn = 0; s.dn = INF32;
            return;
        }
        if (gs == SharedProvenTable::LOST) {
            set_status(s, ST_LOST); s.pn = INF32; s.dn = 0;
            return;
        }
        // 4. Open node
        set_status(s, ST_OPEN);
        if (uniform_h_) { s.pn = 1; s.dn = 1; }
        else heuristic_mode6(p, holder, s.pn, s.dn);
    }

    u32 intern(const Pos& p, bool holder) {
        const u64 key = make_key(p, holder);
        u64 i = mix64(key) & mask_;
        while (table_[i].key_flags & F_USED) {
            if ((table_[i].key_flags & KEY54_MASK) == key) return static_cast<u32>(i);
            i = (i + 1) & mask_;
        }
        if (stored_ * 10 >= cap_ * 8) {
            stop_reason_ = "table full";
            return NONE;
        }
        dirty_.push_back(static_cast<u32>(i));
        init_slot(table_[i], key, p, holder);
        return static_cast<u32>(i);
    }

    Outcome solve(const Pos& root_pos, bool holder_first, double max_seconds,
                  bool uniform_h = false, const std::atomic<bool>* ext_abort = nullptr) {
        uniform_h_ = uniform_h;
        ext_abort_ = ext_abort;
        reset();
        deadline_ = now_sec() + max_seconds;
        root_id_ = intern(root_pos, holder_first);
        if (root_id_ == NONE) return STOPPED;

        while (stop_reason_.empty()) {
            if (ext_abort_ && ext_abort_->load(std::memory_order_relaxed)) {
                stop_reason_ = "aborted";
                break;
            }
            Status st = get_status(table_[root_id_]);
            if (st == ST_SAFE) return PROVEN;
            if (st == ST_LOST) return REFUTED;

            ++global_epoch_;
            Ret r = run_iterative_search(root_id_);
            st = get_status(table_[root_id_]);
            if (st == ST_SAFE) return PROVEN;
            if (st == ST_LOST) return REFUTED;
            if (r.closed) {
                if (promote_closed_component(root_id_, 0)) return PROVEN;
                ++global_epoch_;
            }
            if (now_sec() >= deadline_) {
                stop_reason_ = "time budget";
                break;
            }
        }
        return STOPPED;
    }

    // Extract newly proven SAFE witness subgraph (for PROVEN outcome) and verify closure!
    bool extract_safe_witness(std::vector<std::pair<u64, u16>>& out_holder_moves,
                              std::vector<u64>& out_safe_keys) const {
        out_holder_moves.clear();
        out_safe_keys.clear();
        std::unordered_set<u32> vis;
        std::vector<u32> q;
        vis.insert(root_id_);
        q.push_back(root_id_);

        for (size_t qi = 0; qi < q.size(); ++qi) {
            u32 id = q[qi];
            const Slot& s = table_[id];
            if (get_status(s) != ST_SAFE) return false;
            u64 k54 = s.key_flags & KEY54_MASK;
            u64 k53 = k54 & KEY53_MASK;
            bool holder = is_holder(s);
            Pos p = unpack(k53);

            // Terminal/TB/already-global stops
            if (p.castle == 0 && p.men() <= tb_.max_men && tb_.probe(p) != TB_ILLEGAL) continue;
            if (cannot_be_mated(p, holder)) continue;
            if (shared_.lookup(k54) == SharedProvenTable::SAFE) continue;

            Move ms[MAX_MOVES];
            int n = generate_moves(p, ms);
            if (n == 0) {
                if (holder && in_check(p, 0)) return false;
                continue; // stalemate or opp mated
            }

            out_safe_keys.push_back(k54);
            if (holder) {
                if (!(s.key_flags & F_CHOICE) || s.choice == NONE) return false;
                u32 cid = s.choice;
                if (get_status(table_[cid]) != ST_SAFE) return false;
                u64 want_ckey = table_[cid].key_flags & KEY54_MASK;
                u16 chosen_enc = 0;
                bool found = false;
                for (int i = 0; i < n; ++i) {
                    Pos nxt = apply_move(p, ms[i]);
                    if (make_key(nxt, false) == want_ckey) {
                        chosen_enc = ms[i].encode();
                        found = true;
                        break;
                    }
                }
                if (!found) return false;
                out_holder_moves.emplace_back(k53, chosen_enc);
                if (vis.insert(cid).second) q.push_back(cid);
            } else {
                for (int i = 0; i < n; ++i) {
                    Pos nxt = apply_move(p, ms[i]);
                    if (nxt.castle == 0 && nxt.men() <= tb_.max_men && tb_.probe(nxt) != TB_ILLEGAL) {
                        u8 tv = tb_.probe(nxt);
                        if (!tb_is_draw(tv) && !tb_is_win(tv)) return false;
                        continue;
                    }
                    if (cannot_be_mated(nxt, true)) continue;
                    u64 ckey = make_key(nxt, true);
                    if (shared_.lookup(ckey) == SharedProvenTable::SAFE) continue;
                    u32 cid = find(ckey);
                    if (cid == NONE || get_status(table_[cid]) != ST_SAFE) return false;
                    if (vis.insert(cid).second) q.push_back(cid);
                }
            }
        }
        return true;
    }

    // Extract newly proven acyclic AI_WIN forced-mate DAG (for REFUTED outcome, holder = Human).
    bool extract_win_dag(std::vector<std::pair<u64, u16>>& out_ai_moves,
                         std::vector<u64>& out_lost_keys) const {
        out_ai_moves.clear();
        out_lost_keys.clear();
        std::unordered_set<u32> vis;
        std::vector<u32> q;
        vis.insert(root_id_);
        q.push_back(root_id_);

        for (size_t qi = 0; qi < q.size(); ++qi) {
            u32 id = q[qi];
            const Slot& s = table_[id];
            if (get_status(s) != ST_LOST) return false;
            u64 k54 = s.key_flags & KEY54_MASK;
            u64 k53 = k54 & KEY53_MASK;
            bool holder = is_holder(s); // holder = Human; !holder = AI (winner!)
            Pos p = unpack(k53);

            if (p.castle == 0 && p.men() <= tb_.max_men && tb_.probe(p) != TB_ILLEGAL) continue;
            if (shared_.lookup(k54) == SharedProvenTable::LOST) continue;

            Move ms[MAX_MOVES];
            int n = generate_moves(p, ms);
            if (n == 0) {
                if (holder && in_check(p, 0)) continue; // checkmate leaf!
                return false;
            }

            out_lost_keys.push_back(k54);
            if (!holder) {
                // AI to move: follow s.choice!
                if (!(s.key_flags & F_CHOICE) || s.choice == NONE) return false;
                u32 cid = s.choice;
                if (get_status(table_[cid]) != ST_LOST) return false;
                u64 want_ckey = table_[cid].key_flags & KEY54_MASK;
                u16 chosen_enc = 0;
                bool found = false;
                for (int i = 0; i < n; ++i) {
                    Pos nxt = apply_move(p, ms[i]);
                    if (make_key(nxt, true) == want_ckey) {
                        chosen_enc = ms[i].encode();
                        found = true;
                        break;
                    }
                }
                if (!found) return false;
                out_ai_moves.emplace_back(k53, chosen_enc);
                if (vis.insert(cid).second) q.push_back(cid);
            } else {
                // Human to move: every legal reply must be LOST!
                for (int i = 0; i < n; ++i) {
                    Pos nxt = apply_move(p, ms[i]);
                    if (nxt.castle == 0 && nxt.men() <= tb_.max_men && tb_.probe(nxt) != TB_ILLEGAL) {
                        u8 tv = tb_.probe(nxt);
                        if (!tb_is_win(tv)) return false;
                        continue;
                    }
                    u64 ckey = make_key(nxt, false);
                    if (shared_.lookup(ckey) == SharedProvenTable::LOST) continue;
                    u32 cid = find(ckey);
                    if (cid == NONE || get_status(table_[cid]) != ST_LOST) return false;
                    if (vis.insert(cid).second) q.push_back(cid);
                }
            }
        }
        return true;
    }

    u64 expansions() const { return expansions_; }
    const std::string& stop_reason() const { return stop_reason_; }

private:
    const Tablebase5& tb_;
    const SharedProvenTable& shared_;
    bool uniform_h_ = false;
    const std::atomic<bool>* ext_abort_ = nullptr;
    u64 cap_;
    u64 mask_;
    Slot* table_ = nullptr;
    std::vector<u32> dirty_;

    u64 stored_ = 0;
    u64 expansions_ = 0;
    u64 steps_ = 0;
    u32 root_id_ = NONE;
    u32 global_epoch_ = 0;
    double deadline_ = 0.0;
    std::string stop_reason_;

    struct Ret { u32 pn, dn; u16 min_rely, max_rely; bool closed; };
    struct ChildSlot { u32 id; u16 min_r, max_r; u8 closed; };
    struct Frame {
        u32 id;
        u16 dep;
        u16 n_children;
        u32 th_pn, th_dn;
        u32 pool_off;
        u16 saved_prov_max;
        u32 saved_prov_ep;
        int16_t last_choice;
        int16_t active_child;
        u32 child_old_pn, child_old_dn;
        bool holder;
    };

    std::vector<u32> level_epoch_;
    std::vector<Frame> frames_;
    std::vector<ChildSlot> child_pool_;
    std::vector<u32> scc_vis_;
    std::vector<u32> scc_queue_;

    inline void mark_safe(u32 id) {
        Slot& s = table_[id];
        if (get_status(s) == ST_SAFE) return;
        set_status(s, ST_SAFE);
        s.pn = 0; s.dn = INF32;
    }
    inline void mark_lost(u32 id) {
        Slot& s = table_[id];
        if (get_status(s) == ST_LOST) return;
        set_status(s, ST_LOST);
        s.pn = INF32; s.dn = 0;
    }

    inline bool prov_valid(const Slot& s, u16 cur_dep) const {
        return s.prov_epoch != 0 && s.prov_max_rely < cur_dep && s.prov_epoch == level_epoch_[s.prov_max_rely];
    }

    bool promote_closed_component(u32 start_id, int max_nodes) {
        scc_queue_.clear();
        size_t vis_mask = scc_vis_.size() - 1;
        auto vis_has_or_add = [&](u32 id) -> bool {
            if (scc_queue_.size() * 2 >= scc_vis_.size()) {
                scc_vis_.assign(scc_vis_.size() * 2, NONE);
                vis_mask = scc_vis_.size() - 1;
                for (u32 x : scc_queue_) {
                    size_t j = (x * 2654435761u) & vis_mask;
                    while (scc_vis_[j] != NONE) j = (j + 1) & vis_mask;
                    scc_vis_[j] = x;
                }
            }
            size_t j = (id * 2654435761u) & vis_mask;
            while (scc_vis_[j] != NONE) {
                if (scc_vis_[j] == id) return true;
                j = (j + 1) & vis_mask;
            }
            scc_vis_[j] = id;
            scc_queue_.push_back(id);
            return false;
        };
        auto clear_vis = [&]() {
            if (scc_queue_.size() * 4 > scc_vis_.size()) {
                std::fill(scc_vis_.begin(), scc_vis_.end(), NONE);
            } else {
                for (u32 x : scc_queue_) {
                    size_t j = (x * 2654435761u) & vis_mask;
                    while (scc_vis_[j] != NONE) {
                        if (scc_vis_[j] == x) { scc_vis_[j] = NONE; break; }
                        j = (j + 1) & vis_mask;
                    }
                }
            }
        };

        vis_has_or_add(start_id);
        bool ok = true;
        Move moves[MAX_MOVES];
        for (size_t qi = 0; qi < scc_queue_.size(); ++qi) {
            if (max_nodes > 0 && static_cast<int>(scc_queue_.size()) > max_nodes) { ok = false; break; }
            u32 id = scc_queue_[qi];
            const Slot& s = table_[id];
            Status st = get_status(s);
            if (st == ST_SAFE) continue;
            if (st != ST_EXPANDED) { ok = false; break; }
            if (in_path(s)) { ok = false; break; }

            if (is_holder(s)) {
                if (!(s.key_flags & F_CHOICE) || s.choice == NONE) { ok = false; break; }
                u32 cid = s.choice;
                if (get_status(table_[cid]) != ST_SAFE) vis_has_or_add(cid);
            } else {
                Pos p = unpack(s.key_flags & KEY53_MASK);
                int n = generate_moves(p, moves);
                for (int i = 0; i < n; ++i) {
                    Pos nxt = apply_move(p, moves[i]);
                    u32 cid = find(make_key(nxt, true));
                    if (cid == NONE) { ok = false; break; }
                    if (get_status(table_[cid]) != ST_SAFE) vis_has_or_add(cid);
                }
                if (!ok) break;
            }
        }
        if (ok) {
            for (u32 id : scc_queue_) mark_safe(id);
        }
        clear_vis();
        return ok;
    }

    bool try_push(u32 id, u16 dep, u32 th_pn, u32 th_dn, Ret& out_ret) {
        Slot& s = table_[id];
        Status st = get_status(s);
        if (st == ST_SAFE) { out_ret = {0, INF32, INF_DEP, 0, true}; return true; }
        if (st == ST_LOST) { out_ret = {INF32, 0, INF_DEP, 0, false}; return true; }
        if (in_path(s)) { out_ret = {0, INF32, s.prov_max_rely, s.prov_max_rely, true}; return true; }
        if (prov_valid(s, dep)) { out_ret = {0, INF32, s.prov_min_rely, s.prov_max_rely, true}; return true; }

        const bool holder = is_holder(s);
        const Pos p = unpack(s.key_flags & KEY53_MASK);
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
        if (st == ST_OPEN) set_status(s, ST_EXPANDED);
        ++expansions_;

        Pos cpos[MAX_MOVES];
        u64 ckey[MAX_MOVES];
        for (int i = 0; i < n; ++i) {
            cpos[i] = apply_move(p, moves[i]);
            ckey[i] = make_key(cpos[i], !holder);
            PREFETCH(&table_[mix64(ckey[i]) & mask_]);
        }

        const u32 pool_off = static_cast<u32>(child_pool_.size());
        for (int i = 0; i < n; ++i) {
            u64 k = ckey[i];
            u64 idx = mix64(k) & mask_;
            while (table_[idx].key_flags & F_USED) {
                if ((table_[idx].key_flags & KEY54_MASK) == k) break;
                idx = (idx + 1) & mask_;
            }
            if (!(table_[idx].key_flags & F_USED)) {
                if (stored_ * 10 >= cap_ * 8) {
                    stop_reason_ = "table full";
                    child_pool_.resize(pool_off);
                    out_ret = {s.pn, s.dn, INF_DEP, 0, false};
                    return true;
                }
                dirty_.push_back(static_cast<u32>(idx));
                init_slot(table_[idx], k, cpos[i], !holder);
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
                if (ext_abort_ && ext_abort_->load(std::memory_order_relaxed)) { stop_reason_ = "aborted"; break; }
                if (now_sec() >= deadline_) { stop_reason_ = "time budget"; break; }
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
                    cpn[i] = 0; cdn[i] = INF32; cmin_r[i] = cs.prov_max_rely; cmax_r[i] = cs.prov_max_rely; c_closed[i] = true;
                } else if (cs_rec.closed) {
                    cpn[i] = 0; cdn[i] = INF32; cmin_r[i] = cs_rec.min_r; cmax_r[i] = cs_rec.max_r; c_closed[i] = true;
                } else if (prov_valid(cs, static_cast<u16>(f.dep + 1))) {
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
                u64 sum_dn = 0; u32 max_dn = 0; int non_lost = 0;
                bool all_perm_lost = true;
                int perm_safe_i = -1, closed_i = -1;

                for (int i = 0; i < n; ++i) {
                    if (!c_perm_lost[i]) all_perm_lost = false;
                    if (c_perm_safe[i]) { perm_safe_i = i; break; }
                    if (c_closed[i]) {
                        if (closed_i < 0 || cmin_r[i] > cmin_r[closed_i]) closed_i = i;
                    }
                    if (!c_perm_lost[i]) {
                        ++non_lost; sum_dn += cdn[i];
                        if (cdn[i] > max_dn) max_dn = cdn[i];
                    }
                    bool better = (cpn[i] < pn1);
                    if (!better && cpn[i] == pn1 && best >= 0) {
                        if (cdn[i] != cdn[best]) better = (cdn[i] > cdn[best]);
                        else if ((s.key_flags & F_CHOICE) && child_pool_[off + i].id == s.choice) better = true;
                    }
                    if (better) { pn2 = pn1; pn1 = cpn[i]; best = i; }
                    else if (cpn[i] < pn2) { pn2 = cpn[i]; }
                }

                if (perm_safe_i >= 0) {
                    u32 fid = f.id;
                    s.choice = child_pool_[off + perm_safe_i].id;
                    s.key_flags |= F_CHOICE;
                    pop_frame(f); mark_safe(fid);
                    ret = {0, INF32, INF_DEP, 0, true}; have_ret = true; continue;
                }
                if (all_perm_lost) {
                    u32 fid = f.id;
                    pop_frame(f); mark_lost(fid);
                    ret = {INF32, 0, INF_DEP, 0, false}; have_ret = true; continue;
                }
                if (closed_i >= 0) {
                    u32 fid = f.id; u16 dep = f.dep;
                    s.choice = child_pool_[off + closed_i].id;
                    s.key_flags |= F_CHOICE;
                    u16 min_r = cmin_r[closed_i], max_r = cmax_r[closed_i];
                    pop_frame(f);
                    if (min_r >= dep) {
                        if (promote_closed_component(fid, dep == 0 ? 0 : 4000)) {
                            ret = {0, INF32, INF_DEP, 0, true}; have_ret = true; continue;
                        }
                        if (dep == 0) {
                            ret = {0, INF32, INF_DEP, 0, true}; have_ret = true; continue;
                        }
                    }
                    u16 adj_max_r = (dep > 0 && max_r >= dep) ? static_cast<u16>(dep - 1) : max_r;
                    if (dep > 0 && adj_max_r < dep) {
                        table_[fid].prov_min_rely = min_r;
                        table_[fid].prov_max_rely = adj_max_r;
                        table_[fid].prov_epoch = level_epoch_[adj_max_r];
                    }
                    ret = {0, INF32, min_r, adj_max_r, true}; have_ret = true; continue;
                }

                u32 agg_dn = dag_agg(sum_dn, max_dn, non_lost);
                if (pn1 >= f.th_pn || agg_dn >= f.th_dn) {
                    u32 fid = f.id;
                    pop_frame(f);
                    table_[fid].pn = std::min(MAX_FINITE32, std::max<u32>(1u, pn1));
                    table_[fid].dn = std::min(MAX_FINITE32, std::max<u32>(1u, agg_dn));
                    ret = {table_[fid].pn, table_[fid].dn, INF_DEP, 0, false}; have_ret = true; continue;
                }

                if (f.last_choice != best) {
                    f.last_choice = static_cast<int16_t>(best);
                    level_epoch_[f.dep] = ++global_epoch_;
                    s.choice = child_pool_[off + best].id;
                    s.key_flags |= F_CHOICE;
                }

                u32 child_th_pn = std::min(f.th_pn, scale_th(pn2, 2));
                if (child_th_pn <= cpn[best]) child_th_pn = std::min(f.th_pn, add_sat(cpn[best], 1));
                u32 child_th_dn = child_agg_threshold(f.th_dn, agg_dn, cdn[best]);

                u32 cid = child_pool_[off + best].id;
                f.active_child = static_cast<int16_t>(best);
                f.child_old_pn = table_[cid].pn;
                f.child_old_dn = table_[cid].dn;
                have_ret = try_push(cid, static_cast<u16>(f.dep + 1), child_th_pn, child_th_dn, ret);
            } else {
                int perm_lost_i = -1;
                bool all_perm_safe = true, all_closed = true;
                u16 min_r = INF_DEP, max_r = 0;
                int best = -1;
                u32 dn1 = INF32, dn2 = INF32;
                u64 sum_pn = 0; u32 max_pn = 0; int open_cnt = 0;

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
                    ++open_cnt; sum_pn += cpn[i];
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
                    pop_frame(f); mark_lost(fid);
                    ret = {INF32, 0, INF_DEP, 0, false}; have_ret = true; continue;
                }
                if (all_perm_safe) {
                    u32 fid = f.id;
                    pop_frame(f); mark_safe(fid);
                    ret = {0, INF32, INF_DEP, 0, true}; have_ret = true; continue;
                }
                if (all_closed) {
                    u32 fid = f.id; u16 dep = f.dep;
                    pop_frame(f);
                    if (min_r >= dep) {
                        if (promote_closed_component(fid, dep == 0 ? 0 : 4000)) {
                            ret = {0, INF32, INF_DEP, 0, true}; have_ret = true; continue;
                        }
                        if (dep == 0) {
                            ret = {0, INF32, INF_DEP, 0, true}; have_ret = true; continue;
                        }
                    }
                    u16 adj_max_r = (dep > 0 && max_r >= dep) ? static_cast<u16>(dep - 1) : max_r;
                    if (dep > 0 && adj_max_r < dep) {
                        table_[fid].prov_min_rely = min_r;
                        table_[fid].prov_max_rely = adj_max_r;
                        table_[fid].prov_epoch = level_epoch_[adj_max_r];
                    }
                    ret = {0, INF32, min_r, adj_max_r, true}; have_ret = true; continue;
                }

                u32 agg_pn = dag_agg(sum_pn, max_pn, open_cnt);
                if (agg_pn >= f.th_pn || dn1 >= f.th_dn) {
                    u32 fid = f.id;
                    pop_frame(f);
                    table_[fid].pn = std::min(MAX_FINITE32, std::max<u32>(1u, agg_pn));
                    table_[fid].dn = std::min(MAX_FINITE32, std::max<u32>(1u, dn1));
                    ret = {table_[fid].pn, table_[fid].dn, INF_DEP, 0, false}; have_ret = true; continue;
                }

                u32 child_th_pn = child_agg_threshold(f.th_pn, agg_pn, cpn[best]);
                u32 child_th_dn = std::min(f.th_dn, scale_th(dn2, 2));
                if (child_th_dn <= cdn[best]) child_th_dn = std::min(f.th_dn, add_sat(cdn[best], 1));

                u32 cid = child_pool_[off + best].id;
                f.active_child = static_cast<int16_t>(best);
                f.child_old_pn = table_[cid].pn;
                f.child_old_dn = table_[cid].dn;
                have_ret = try_push(cid, static_cast<u16>(f.dep + 1), child_th_pn, child_th_dn, ret);
            }
        }
        while (!frames_.empty()) pop_frame(frames_.back());
        return ret;
    }
};

// ============================================================================
// Certificate Loader (reads existing raw .txt weak-draw certificates)
// ============================================================================
struct OldCert {
    std::string name;
    Pos root{};
    bool root_white_turn = true;
    bool holder_is_white = true;
    // raw pack_raw(holder_pov) -> Move::encode()
    std::unordered_map<u64, u16> policy;
};

bool load_old_cert(const std::string& path, OldCert& out) {
    std::ifstream f(path);
    if (!f) return false;
    out.name = fs::path(path).stem().string();
    std::string tag, bstr, tstr, cstr, hstr;
    if (!(f >> tag >> bstr >> tstr >> cstr >> hstr) || tag != "SAFE") return false;
    out.root_white_turn = (tstr == "white");
    out.holder_is_white = (hstr == "white");
    if (!parse_board(bstr, cstr, out.root_white_turn ? 0 : 1, out.root)) return false;

    std::string line;
    std::getline(f, line); // consume newline
    out.policy.reserve(65536);
    while (std::getline(f, line)) {
        if (line.empty()) continue;
        size_t s1 = line.find(' ');
        if (s1 == std::string::npos) continue;
        size_t s2 = line.find(' ', s1 + 1);
        if (s2 == std::string::npos) continue;
        std::string pb = line.substr(0, s1);
        int rights = std::atoi(line.substr(s1 + 1, s2 - s1 - 1).c_str());
        std::string mv_s = line.substr(s2 + 1);
        while (!mv_s.empty() && (mv_s.back() == '\r' || mv_s.back() == '\n')) mv_s.pop_back();

        std::string rstr;
        if (rights & 1) rstr += 'w';
        if (rights & 2) rstr += 'b';
        if (rstr.empty()) rstr = "-";
        Pos p{};
        if (!parse_board(pb, rstr, out.holder_is_white ? 0 : 1, p)) continue;
        Move m{};
        if (!find_move_by_str(p, out.holder_is_white, mv_s, m)) {
            std::fprintf(stderr, "ERROR: Illegal move '%s' in %s at %s\n", mv_s.c_str(), path.c_str(), pb.c_str());
            return false;
        }
        out.policy[pack_raw(p)] = m.encode();
    }
    return true;
}

// Seed GlobalKnowledge's Human-SAFE witness + SharedProvenTable from ALL verified draw certificates!
void seed_from_old_certs(const std::vector<OldCert>& certs, const Tablebase5& tb, GlobalKnowledge& gk) {
    u64 seeded_h = 0, seeded_o = 0;
    for (const auto& c : certs) {
        for (const auto& kv : c.policy) {
            Pos hp = unpack(kv.first);
            if (hp.castle == 0 && hp.men() <= tb.max_men && tb.probe(hp) != TB_ILLEGAL) continue;
            bool mir = false;
            u64 ck = pack_canonical(hp, &mir);
            u16 cmv = mir ? mirror_move_enc(kv.second) : kv.second;
            if (gk.human_safe_move.emplace(ck, cmv).second) {
                ++seeded_h;
            }
            if (gk.proven.insert(ck | HOLDER_BIT, SharedProvenTable::SAFE)) {
                // inserted
            }
            Move m{};
            if (find_move_by_enc(hp, kv.second, m)) {
                Pos op = apply_move(hp, m);
                if (op.castle != 0 || op.men() > tb.max_men || tb.probe(op) == TB_ILLEGAL) {
                    if (gk.proven.insert(pack_canonical(op), SharedProvenTable::SAFE)) ++seeded_o;
                }
            }
        }
    }
    std::printf("Seeded from %zu old certs: +%llu canonical Holder-SAFE moves, +%llu Opp-SAFE states (total proven=%llu)\n",
        certs.size(), (unsigned long long)seeded_h, (unsigned long long)seeded_o,
        (unsigned long long)gk.proven.size());
    std::fflush(stdout);
}

// Fast 1-ply / TB5 / cache classifier for an AI-to-move position u (where AI >= Draw is already known).
// Returns: 0 = UNKNOWN, 1 = EXACT_DRAW, 2 = EXACT_AI_WIN (and records winning move if 1-ply).
int fast_classify_ai_node(const Pos& u, const Tablebase5& tb, GlobalKnowledge& gk) {
    if (u.castle == 0 && u.men() <= tb.max_men) {
        u8 tv = tb.probe(u);
        if (tv != TB_ILLEGAL) {
            if (tb_is_draw(tv)) return 1;
            if (tb_is_win(tv)) return 2;
            std::fprintf(stderr, "FATAL: TB says AI loses in verified AI>=Draw position %s!\n", board_str(u).c_str());
            std::exit(8);
        }
    }
    if (cannot_be_mated(u, false)) return 1; // AI cannot mate Human => DRAW

    Move ms[MAX_MOVES];
    int n = generate_moves(u, ms);
    if (n == 0) {
        if (in_check(u, 0)) {
            std::fprintf(stderr, "FATAL: AI checkmated in verified AI>=Draw position %s!\n", board_str(u).c_str());
            std::exit(8);
        }
        return 1; // stalemate => DRAW
    }

    bool mir = false;
    u64 ck = pack_canonical(u, &mir);
    u8 gs = gk.proven.lookup(ck); // holder_to_move = false (Human = Holder)
    if (gs == SharedProvenTable::SAFE) return 1;
    if (gs == SharedProvenTable::LOST) return 2;

    // 1-ply instant check: does AI have a move into checkmate, TB Human-LOSS, or known LOST?
    for (int i = 0; i < n; ++i) {
        Pos q = apply_move(u, ms[i]);
        bool q_wins = false;
        if (q.castle == 0 && q.men() <= tb.max_men && tb.probe(q) != TB_ILLEGAL) {
            if (tb_is_loss(tb.probe(q))) q_wins = true;
        } else {
            Move qms[MAX_MOVES];
            int qn = generate_moves(q, qms);
            if (qn == 0 && in_check(q, 0)) {
                q_wins = true;
            } else if (gk.proven.lookup(pack_canonical(q) | HOLDER_BIT) == SharedProvenTable::LOST) {
                q_wins = true;
            }
        }
        if (q_wins) {
            u16 cmv = mir ? mirror_move_enc(ms[i].encode()) : ms[i].encode();
            std::lock_guard<std::mutex> lk(gk.mu);
            gk.ai_win_move.emplace(ck, cmv);
            gk.proven.insert(ck, SharedProvenTable::LOST);
            return 2;
        }
    }
    return 0;
}

// Compute exact/DAG DTM for all entries in gk.ai_win_move via Bellman fixed-point (also verifies acyclicity!).
bool compute_and_verify_win_dtms(const Tablebase5& tb, GlobalKnowledge& gk) {
    std::lock_guard<std::mutex> lk(gk.mu);
    gk.ai_win_dtm.clear();
    gk.ai_win_dtm.reserve(gk.ai_win_move.size());

    // Helper: evaluate a Human-to-move position q (all legal replies must have finite DTM).
    // Returns true and sets out_dtm if every legal reply is resolved.
    auto eval_human = [&](const Pos& q, u16& out_dtm) -> bool {
        if (q.castle == 0 && q.men() <= tb.max_men) {
            u8 tv = tb.probe(q);
            if (tv != TB_ILLEGAL) {
                if (!tb_is_loss(tv)) return false;
                out_dtm = tv;
                return true;
            }
        }
        Move ms[MAX_MOVES];
        int n = generate_moves(q, ms);
        if (n == 0) {
            if (!in_check(q, 0)) return false;
            out_dtm = 0;
            return true;
        }
        u16 worst = 0;
        for (int i = 0; i < n; ++i) {
            Pos r = apply_move(q, ms[i]);
            u16 rd = 0;
            if (r.castle == 0 && r.men() <= tb.max_men && tb.probe(r) != TB_ILLEGAL) {
                u8 tv = tb.probe(r);
                if (!tb_is_win(tv)) return false;
                rd = tv;
            } else {
                auto it = gk.ai_win_dtm.find(pack_canonical(r));
                if (it == gk.ai_win_dtm.end()) return false;
                rd = it->second;
            }
            if (rd + 1 > worst) worst = static_cast<u16>(rd + 1);
        }
        out_dtm = worst;
        return true;
    };

    // Iterative topological/Bellman relaxation over ai_win_move
    std::vector<u64> pending;
    pending.reserve(gk.ai_win_move.size());
    for (const auto& kv : gk.ai_win_move) pending.push_back(kv.first);

    int pass = 0;
    while (!pending.empty()) {
        ++pass;
        std::vector<u64> next_pending;
        next_pending.reserve(pending.size());
        size_t resolved_now = 0;
        for (u64 ck : pending) {
            Pos p = unpack(ck);
            u16 mv_enc = gk.ai_win_move[ck];
            Move m{};
            if (!find_move_by_enc(p, mv_enc, m)) {
                std::fprintf(stderr, "FATAL: Illegal ai_win_move at %s!\n", board_str(p).c_str());
                return false;
            }
            Pos q = apply_move(p, m);
            u16 qd = 0;
            if (eval_human(q, qd)) {
                gk.ai_win_dtm[ck] = static_cast<u16>(qd + 1);
                ++resolved_now;
            } else {
                next_pending.push_back(ck);
            }
        }
        if (resolved_now == 0) {
            std::fprintf(stderr, "FATAL: Acyclicity/DTM verification failed! %zu unresolved AI_WIN nodes (cycle or missing child)!\n",
                next_pending.size());
            for (size_t i = 0; i < std::min<size_t>(5, next_pending.size()); ++i) {
                Pos p = unpack(next_pending[i]);
                std::fprintf(stderr, "  sample unresolved: %s castle=%d\n", board_str(p).c_str(), (int)p.castle);
            }
            return false;
        }
        pending.swap(next_pending);
    }

    // Bonus: 2 shortening passes — if an AI_WIN node has ANY legal move to an even shorter resolved mate, upgrade it!
    for (int sp = 0; sp < 4; ++sp) {
        size_t improved = 0;
        for (auto& kv : gk.ai_win_move) {
            u64 ck = kv.first;
            Pos p = unpack(ck);
            u16 cur_d = gk.ai_win_dtm[ck];
            Move ms[MAX_MOVES];
            int n = generate_moves(p, ms);
            for (int i = 0; i < n; ++i) {
                Pos q = apply_move(p, ms[i]);
                u16 qd = 0;
                if (eval_human(q, qd) && static_cast<u16>(qd + 1) < cur_d) {
                    cur_d = static_cast<u16>(qd + 1);
                    kv.second = ms[i].encode();
                    gk.ai_win_dtm[ck] = cur_d;
                    ++improved;
                }
            }
        }
        if (improved == 0) break;
    }

    std::printf("  AI_WIN acyclicity & DTM check PASSED: %zu nodes resolved in %d passes.\n",
        gk.ai_win_dtm.size(), pass);
    return true;
}

// Save exact claim draw policy: raw >=6-men (or castle!=0) AI-to-move DRAW states.
bool save_claim_exact(const std::string& path, const OldCert& cert, int root_outcome,
                      const std::unordered_map<u64, u16>& draw_policy) {
    std::ofstream f(path, std::ios::binary);
    if (!f) return false;
    const char magic[8] = {'M','C','E','X','C','1','\0','\0'};
    u64 root_raw = pack_raw(cert.root);
    u8 flags = (cert.root_white_turn ? 1 : 0) | (cert.holder_is_white ? 2 : 0) | ((root_outcome & 3) << 2);
    u8 pad[7]{};
    u64 n = draw_policy.size();
    f.write(magic, 8);
    f.write(reinterpret_cast<const char*>(&root_raw), 8);
    f.write(reinterpret_cast<const char*>(&flags), 1);
    f.write(reinterpret_cast<const char*>(pad), 7);
    f.write(reinterpret_cast<const char*>(&n), 8);
    for (const auto& kv : draw_policy) {
        u64 k = kv.first;
        u16 mv = kv.second;
        f.write(reinterpret_cast<const char*>(&k), 8);
        f.write(reinterpret_cast<const char*>(&mv), 2);
    }
    return f.good();
}

// Upgrade one claim top-down via BFS with parallel AO* workers!
bool upgrade_one_claim(const OldCert& cert, const Tablebase5& tb, GlobalKnowledge& gk,
                       int threads, int worker_log2, double tier1_sec, double /*tier2_sec*/,
                       const std::string& out_claim_path,
                       const std::string& wins_path, const std::string& safe_path) {
    double tc0 = now_sec();
    std::printf("\n====================================================================\n");
    std::printf("Upgrading %s (old policy=%zu, AI=%s, root_turn=%s)\n",
        cert.name.c_str(), cert.policy.size(),
        cert.holder_is_white ? "white" : "black",
        cert.root_white_turn ? "white" : "black");
    std::fflush(stdout);

    // Pre-create reusable Tier-1 workers (one per thread)
    std::vector<std::unique_ptr<FastAOWorker>> workers;
    workers.reserve(threads);
    for (int t = 0; t < threads; ++t) {
        workers.push_back(std::make_unique<FastAOWorker>(worker_log2, tb, gk.proven));
    }

    auto solve_batch = [&](const std::vector<Pos>& todo_pos, int& n_draw, int& n_win) -> bool {
        n_draw = 0; n_win = 0;
        if (todo_pos.empty()) return true;

        std::vector<Pos> retry_list;
        std::mutex retry_mu;
        std::atomic<size_t> next_i{0};
        std::atomic<int> solved_draw{0}, solved_win{0};
        std::atomic<u64> total_exp{0};

        auto commit_worker = [&](FastAOWorker& w, FastAOWorker::Outcome out, const Pos& p) -> bool {
            if (out == FastAOWorker::PROVEN) {
                std::vector<std::pair<u64, u16>> hmoves;
                std::vector<u64> skeys;
                if (!w.extract_safe_witness(hmoves, skeys)) {
                    std::fprintf(stderr, "FATAL: extract_safe_witness failed at %s!\n", board_str(p).c_str());
                    return false;
                }
                std::lock_guard<std::mutex> lk(gk.mu);
                for (const auto& kv : hmoves) gk.human_safe_move.emplace(kv.first, kv.second);
                for (u64 sk : skeys) gk.proven.insert(sk, SharedProvenTable::SAFE);
                solved_draw.fetch_add(1, std::memory_order_relaxed);
                return true;
            }
            if (out == FastAOWorker::REFUTED) {
                std::vector<std::pair<u64, u16>> amoves;
                std::vector<u64> lkeys;
                if (!w.extract_win_dag(amoves, lkeys)) {
                    std::fprintf(stderr, "FATAL: extract_win_dag failed at %s!\n", board_str(p).c_str());
                    return false;
                }
                std::lock_guard<std::mutex> lk(gk.mu);
                for (const auto& kv : amoves) gk.ai_win_move.emplace(kv.first, kv.second);
                for (u64 lk_key : lkeys) gk.proven.insert(lk_key, SharedProvenTable::LOST);
                solved_win.fetch_add(1, std::memory_order_relaxed);
                return true;
            }
            return false;
        };

        std::atomic<bool> fatal{false};
        int use_t = std::min<int>(threads, static_cast<int>(todo_pos.size()));
        std::vector<std::thread> ths;
        for (int t = 0; t < use_t; ++t) {
            ths.emplace_back([&, t]() {
                FastAOWorker& w = *workers[t];
                while (!fatal.load(std::memory_order_relaxed)) {
                    size_t idx = next_i.fetch_add(1, std::memory_order_relaxed);
                    if (idx >= todo_pos.size()) break;
                    const Pos& p = todo_pos[idx];

                    // Re-check fast classifier (another thread may have just solved a superset!)
                    int fc = fast_classify_ai_node(p, tb, gk);
                    if (fc == 1) { solved_draw.fetch_add(1, std::memory_order_relaxed); continue; }
                    if (fc == 2) { solved_win.fetch_add(1, std::memory_order_relaxed); continue; }

                    auto out = w.solve(p, false, tier1_sec);
                    total_exp.fetch_add(w.expansions(), std::memory_order_relaxed);
                    if (out == FastAOWorker::STOPPED) {
                        std::lock_guard<std::mutex> lk(retry_mu);
                        retry_list.push_back(p);
                    } else {
                        if (!commit_worker(w, out, p)) fatal.store(true);
                    }
                }
            });
        }
        for (auto& th : ths) th.join();
        if (fatal.load()) return false;

        // Recursive Parallel AND/OR Decomposition for hard AI-to-move positions!
        // Returns 1 = DRAW (SAFE), 2 = AI_WIN (LOST), 0 = FATAL FAILURE.
        std::unordered_set<u64> split_anc;
        auto solve_hard_ai = [&](auto&& self, const Pos& p, int split_depth, int indent) -> int {
            int fc = fast_classify_ai_node(p, tb, gk);
            if (fc == 1 || fc == 2) return fc;

            u64 pck_guard = pack_canonical(p);
            bool on_anc = !split_anc.insert(pck_guard).second;
            int eff_split = on_anc ? 0 : split_depth;
            auto unguard = [&]() { if (!on_anc) split_anc.erase(pck_guard); };

            double t1 = now_sec();
            std::string pad(static_cast<size_t>(indent) * 2, ' ');
            Move ms[MAX_MOVES];
            int n = generate_moves(p, ms);

            // Collect unresolved AI moves -> Human-to-move children q_j
            std::vector<int> pending_q;
            int winning_j = -1;
            for (int j = 0; j < n; ++j) {
                Pos q = apply_move(p, ms[j]);
                if (q.castle == 0 && q.men() <= tb.max_men && tb.probe(q) != TB_ILLEGAL) {
                    if (tb_is_loss(tb.probe(q))) { winning_j = j; break; }
                    continue;
                }
                if (cannot_be_mated(q, true)) continue;
                Move qms[MAX_MOVES];
                if (generate_moves(q, qms) == 0) {
                    if (in_check(q, 0)) { winning_j = j; break; }
                    continue;
                }
                u8 qgs = gk.proven.lookup(pack_canonical(q) | HOLDER_BIT);
                if (qgs == SharedProvenTable::SAFE) continue;
                if (qgs == SharedProvenTable::LOST) { winning_j = j; break; }
                pending_q.push_back(j);
            }

            auto commit_ai_win_root = [&](int wj) -> int {
                bool mir = false;
                u64 pck = pack_canonical(p, &mir);
                u16 cmv = mir ? mirror_move_enc(ms[wj].encode()) : ms[wj].encode();
                std::lock_guard<std::mutex> lk(gk.mu);
                gk.ai_win_move.emplace(pck, cmv);
                gk.proven.insert(pck, SharedProvenTable::LOST);
                unguard();
                return 2;
            };
            auto commit_ai_draw_root = [&]() -> int {
                u64 pck = pack_canonical(p);
                std::lock_guard<std::mutex> lk(gk.mu);
                gk.proven.insert(pck, SharedProvenTable::SAFE);
                unguard();
                return 1;
            };

            if (winning_j >= 0) return commit_ai_win_root(winning_j);
            if (pending_q.empty()) return commit_ai_draw_root();

            std::sort(pending_q.begin(), pending_q.end(), [&](int a, int b) {
                auto sc = [&](int k) {
                    Pos q = apply_move(p, ms[k]);
                    int s = 0;
                    if (in_check(q, 0)) s += 1000;
                    if (ms[k].captured) s += 100 + MAT_VAL[ms[k].captured] * 10;
                    if (ms[k].promo) s += 80;
                    return s;
                };
                return sc(a) > sc(b);
            });

            // Quick parallel sweep over pending Human-to-move children q_j
            struct SweepCfg { int log2_tt; int par; double sec; bool uniform; };
            std::vector<SweepCfg> q_sweeps;
            if (eff_split > 0) {
                q_sweeps = { {22, std::min(threads, 8), 3.0, false}, {23, std::min(threads, 4), 10.0, false} };
            } else {
                q_sweeps = { {22, std::min(threads, 8), 5.0, false}, {24, std::min(threads, 2), 35.0, false},
                             {25, 1, 120.0, false}, {25, 1, 120.0, true} };
            }

            for (const auto& sc : q_sweeps) {
                if (winning_j >= 0 || pending_q.empty()) break;
                std::atomic<bool> found_win{false};
                std::atomic<int> win_j{-1};
                std::atomic<size_t> next_pi{0};
                std::atomic<bool> r_fatal{false};
                std::vector<int> next_pq;
                std::mutex np_mu;

                int use_par = std::min<int>(sc.par, static_cast<int>(pending_q.size()));
                std::vector<std::thread> rths;
                for (int t = 0; t < use_par; ++t) {
                    rths.emplace_back([&]() {
                        FastAOWorker rw(sc.log2_tt, tb, gk.proven);
                        while (!found_win.load(std::memory_order_relaxed) && !r_fatal.load(std::memory_order_relaxed)) {
                            size_t pi = next_pi.fetch_add(1, std::memory_order_relaxed);
                            if (pi >= pending_q.size()) break;
                            int j = pending_q[pi];
                            Pos q = apply_move(p, ms[j]);
                            u8 qgs = gk.proven.lookup(pack_canonical(q) | HOLDER_BIT);
                            if (qgs == SharedProvenTable::SAFE) continue;
                            if (qgs == SharedProvenTable::LOST) {
                                win_j.store(j, std::memory_order_relaxed);
                                found_win.store(true, std::memory_order_relaxed);
                                break;
                            }
                            auto cout = rw.solve(q, true, sc.sec, sc.uniform, &found_win);
                            if (found_win.load(std::memory_order_relaxed)) break;
                            if (cout == FastAOWorker::PROVEN) {
                                std::vector<std::pair<u64, u16>> hmoves;
                                std::vector<u64> skeys;
                                if (!rw.extract_safe_witness(hmoves, skeys)) { r_fatal.store(true); return; }
                                std::lock_guard<std::mutex> lk(gk.mu);
                                for (const auto& kv : hmoves) gk.human_safe_move.emplace(kv.first, kv.second);
                                for (u64 sk : skeys) gk.proven.insert(sk, SharedProvenTable::SAFE);
                            } else if (cout == FastAOWorker::REFUTED) {
                                std::vector<std::pair<u64, u16>> amoves;
                                std::vector<u64> lkeys;
                                if (!rw.extract_win_dag(amoves, lkeys)) { r_fatal.store(true); return; }
                                {
                                    std::lock_guard<std::mutex> lk(gk.mu);
                                    for (const auto& kv : amoves) gk.ai_win_move.emplace(kv.first, kv.second);
                                    for (u64 lk_key : lkeys) gk.proven.insert(lk_key, SharedProvenTable::LOST);
                                }
                                win_j.store(j, std::memory_order_relaxed);
                                found_win.store(true, std::memory_order_relaxed);
                                break;
                            } else {
                                std::lock_guard<std::mutex> lk(np_mu);
                                next_pq.push_back(j);
                            }
                        }
                    });
                }
                for (auto& th : rths) th.join();
                if (r_fatal.load()) { unguard(); return 0; }
                if (found_win.load()) { winning_j = win_j.load(); break; }
                pending_q.swap(next_pq);
            }

            if (winning_j >= 0) return commit_ai_win_root(winning_j);
            if (pending_q.empty()) return commit_ai_draw_root();

            if (eff_split <= 0) {
                std::fprintf(stderr, "FATAL: Exhausted base split on %s (%zu open q children)!\n",
                    board_str(p).c_str(), pending_q.size());
                unguard();
                return 0;
            }

            // Still-open Human-to-move children q_j -> split each q_j into its Human replies r_k (AI-to-move)!
            for (int j : pending_q) {
                Pos q = apply_move(p, ms[j]);
                u8 qgs = gk.proven.lookup(pack_canonical(q) | HOLDER_BIT);
                if (qgs == SharedProvenTable::SAFE) continue;
                if (qgs == SharedProvenTable::LOST) return commit_ai_win_root(j);

                std::printf("%s  [Split d=%d] %s -> %s (%s, men=%d) splitting Human replies...\n",
                    pad.c_str(), eff_split, board_str(p).c_str(),
                    move_str(ms[j], true).c_str(), board_str(q).c_str(), q.men());
                std::fflush(stdout);

                Move hms[MAX_MOVES];
                int hn = generate_moves(q, hms);
                int safe_reply_k = -1;
                std::vector<int> pending_r;

                for (int k = 0; k < hn; ++k) {
                    Pos r = apply_move(q, hms[k]);
                    int rfc = fast_classify_ai_node(r, tb, gk);
                    if (rfc == 1) { safe_reply_k = k; break; }
                    if (rfc == 2) continue;
                    pending_r.push_back(k);
                }

                // Parallel quick sweep over Human replies r_k (AI-to-move, holder=false!)
                if (safe_reply_k < 0 && !pending_r.empty()) {
                    const SweepCfg r_sweeps[] = {
                        {22, std::min(threads, 8),  3.0, false},
                        {23, std::min(threads, 4), 10.0, false},
                    };
                    for (const auto& rsc : r_sweeps) {
                        if (safe_reply_k >= 0 || pending_r.empty()) break;
                        std::atomic<bool> found_safe{false};
                        std::atomic<int> safe_k{-1};
                        std::atomic<size_t> next_ri{0};
                        std::atomic<bool> r_fatal{false};
                        std::vector<int> next_pr;
                        std::mutex npr_mu;

                        int use_par = std::min<int>(rsc.par, static_cast<int>(pending_r.size()));
                        std::vector<std::thread> rths;
                        for (int t = 0; t < use_par; ++t) {
                            rths.emplace_back([&]() {
                                FastAOWorker rw(rsc.log2_tt, tb, gk.proven);
                                while (!found_safe.load(std::memory_order_relaxed) && !r_fatal.load(std::memory_order_relaxed)) {
                                    size_t ri = next_ri.fetch_add(1, std::memory_order_relaxed);
                                    if (ri >= pending_r.size()) break;
                                    int k = pending_r[ri];
                                    Pos r = apply_move(q, hms[k]);
                                    int rfc = fast_classify_ai_node(r, tb, gk);
                                    if (rfc == 1) {
                                        safe_k.store(k, std::memory_order_relaxed);
                                        found_safe.store(true, std::memory_order_relaxed);
                                        break;
                                    }
                                    if (rfc == 2) continue;

                                    auto rout = rw.solve(r, false, rsc.sec, rsc.uniform, &found_safe);
                                    if (found_safe.load(std::memory_order_relaxed)) break;
                                    if (rout == FastAOWorker::PROVEN) {
                                        std::vector<std::pair<u64, u16>> hmoves;
                                        std::vector<u64> skeys;
                                        if (!rw.extract_safe_witness(hmoves, skeys)) { r_fatal.store(true); return; }
                                        {
                                            std::lock_guard<std::mutex> lk(gk.mu);
                                            for (const auto& kv : hmoves) gk.human_safe_move.emplace(kv.first, kv.second);
                                            for (u64 sk : skeys) gk.proven.insert(sk, SharedProvenTable::SAFE);
                                        }
                                        safe_k.store(k, std::memory_order_relaxed);
                                        found_safe.store(true, std::memory_order_relaxed);
                                        break;
                                    } else if (rout == FastAOWorker::REFUTED) {
                                        std::vector<std::pair<u64, u16>> amoves;
                                        std::vector<u64> lkeys;
                                        if (!rw.extract_win_dag(amoves, lkeys)) { r_fatal.store(true); return; }
                                        std::lock_guard<std::mutex> lk(gk.mu);
                                        for (const auto& kv : amoves) gk.ai_win_move.emplace(kv.first, kv.second);
                                        for (u64 lk_key : lkeys) gk.proven.insert(lk_key, SharedProvenTable::LOST);
                                    } else {
                                        std::lock_guard<std::mutex> lk(npr_mu);
                                        next_pr.push_back(k);
                                    }
                                }
                            });
                        }
                        for (auto& th : rths) th.join();
                        if (r_fatal.load()) { unguard(); return 0; }
                        if (found_safe.load()) { safe_reply_k = safe_k.load(); break; }
                        pending_r.swap(next_pr);
                    }
                }

                // Recurse on any still-open r_k!
                if (safe_reply_k < 0 && !pending_r.empty()) {
                    for (int k : pending_r) {
                        Pos r = apply_move(q, hms[k]);
                        int res = self(self, r, eff_split - 1, indent + 1);
                        if (res == 0) { unguard(); return 0; }
                        if (res == 1) { safe_reply_k = k; break; }
                    }
                }

                bool qmir = false;
                u64 qck = pack_canonical(q, &qmir);
                if (safe_reply_k >= 0) {
                    u16 qcmv = qmir ? mirror_move_enc(hms[safe_reply_k].encode()) : hms[safe_reply_k].encode();
                    std::lock_guard<std::mutex> lk(gk.mu);
                    gk.human_safe_move.emplace(qck, qcmv);
                    gk.proven.insert(qck | HOLDER_BIT, SharedProvenTable::SAFE);
                    std::printf("%s  [Split d=%d] %s -> SAFE via %s (%.1fs)\n",
                        pad.c_str(), eff_split, move_str(ms[j], true).c_str(),
                        move_str(hms[safe_reply_k], true).c_str(), now_sec() - t1);
                    std::fflush(stdout);
                } else {
                    // ALL Human replies from q are proven AI_WIN! So q is LOST and p -> q is AI_WIN!
                    {
                        std::lock_guard<std::mutex> lk(gk.mu);
                        gk.proven.insert(qck | HOLDER_BIT, SharedProvenTable::LOST);
                    }
                    std::printf("%s  [Split d=%d] %s -> AI_WIN (all %d Human replies refuted in %.1fs)!\n",
                        pad.c_str(), eff_split, move_str(ms[j], true).c_str(), hn, now_sec() - t1);
                    std::fflush(stdout);
                    return commit_ai_win_root(j);
                }
            }

            return commit_ai_draw_root();
        };

        if (!retry_list.empty()) {
            std::printf("    [Tier-2/3] %zu hard position(s) entering recursive AND/OR decomposition...\n",
                retry_list.size());
            std::fflush(stdout);
            for (size_t ri = 0; ri < retry_list.size(); ++ri) {
                const Pos& p = retry_list[ri];
                double t1 = now_sec();
                split_anc.clear();
                int res = solve_hard_ai(solve_hard_ai, p, /*split_depth=*/6, 2);
                if (res == 0) return false;
                if (res == 1) ++solved_draw;
                else ++solved_win;
                std::printf("      Hard [%zu/%zu] %s (men=%d) -> %s in %.2fs!\n",
                    ri + 1, retry_list.size(), board_str(p).c_str(), p.men(),
                    res == 1 ? "DRAW" : "AI_WIN", now_sec() - t1);
                std::fflush(stdout);
            }
            gk.save_binary(wins_path, safe_path);
        }

        n_draw = solved_draw.load();
        n_win = solved_win.load();
        return true;
    };

    // Determine initial AI-to-move frontier
    std::unordered_map<u64, u16> exact_draw_policy;
    std::unordered_set<u64> visited_ai;
    std::vector<Pos> frontier;
    int root_outcome = 1; // 1=DRAW, 2=AI_WIN

    // Helper: check if root is AI-to-move (e.g. Claim 1: root is White=AI; Claim 2: root is Black=AI!)
    bool root_is_ai = (cert.root_white_turn == cert.holder_is_white);
    if (!root_is_ai) {
        std::fprintf(stderr, "FATAL: Expected cert root to be AI-to-move!\n");
        return false;
    }

    // First classify the root itself! (Catches losing Claim 2 branches like 1. b1c2, a1a3, a1a4, c1a2 immediately!)
    int rfc = fast_classify_ai_node(cert.root, tb, gk);
    if (rfc == 0) {
        int nd = 0, nw = 0;
        if (!solve_batch({cert.root}, nd, nw)) return false;
        rfc = fast_classify_ai_node(cert.root, tb, gk);
    }
    if (rfc == 2) {
        root_outcome = 2;
        std::printf("  ROOT PROVEN AI_WIN (blunder at root! Entire old draw subtree of %zu states PRUNED!) in %.2fs!\n",
            cert.policy.size(), now_sec() - tc0);
        if (!save_claim_exact(out_claim_path, cert, root_outcome, exact_draw_policy)) return false;
        return true;
    }
    if (rfc != 1) {
        std::fprintf(stderr, "FATAL: Root classification failed (%d)!\n", rfc);
        return false;
    }

    root_outcome = 1;
    u64 rraw = pack_raw(cert.root);
    visited_ai.insert(rraw);
    frontier.push_back(cert.root);

    int depth = 0;
    u64 total_human_moves = 0;
    u64 total_tb5_exits = 0;
    u64 total_pruned_wins = 0;
    u64 total_ao_solved = 0;

    while (!frontier.empty()) {
        // 1. Expand all DRAW AI-to-move states in current frontier using old_cert policy,
        //    collecting all legal Human replies that need exact classification.
        std::vector<Pos> human_replies_raw;
        for (const Pos& u : frontier) {
            if (u.castle == 0 && u.men() <= tb.max_men && tb.probe(u) != TB_ILLEGAL) {
                ++total_tb5_exits;
                continue;
            }
            if (cannot_be_mated(u, false)) continue;
            Move ms[MAX_MOVES];
            int un = generate_moves(u, ms);
            if (un == 0) continue; // stalemate

            u64 uraw = pack_raw(u);
            auto it = cert.policy.find(uraw);
            if (it == cert.policy.end()) {
                std::fprintf(stderr, "FATAL: State %s (castle=%d) missing from old cert %s!\n",
                    board_str(u).c_str(), (int)u.castle, cert.name.c_str());
                return false;
            }
            u16 mv_enc = it->second;
            exact_draw_policy[uraw] = mv_enc;

            Move ai_m{};
            if (!find_move_by_enc(u, mv_enc, ai_m)) {
                std::fprintf(stderr, "FATAL: Illegal move in old cert at %s!\n", board_str(u).c_str());
                return false;
            }
            Pos w = apply_move(u, ai_m); // Human to move!
            if (w.castle == 0 && w.men() <= tb.max_men && tb.probe(w) != TB_ILLEGAL) {
                ++total_tb5_exits;
                continue;
            }
            Move hms[MAX_MOVES];
            int hn = generate_moves(w, hms);
            for (int i = 0; i < hn; ++i) {
                ++total_human_moves;
                Pos nxt = apply_move(w, hms[i]); // AI to move!
                human_replies_raw.push_back(nxt);
            }
        }

        // 2. Fast-filter human_replies_raw & deduplicate unresolved canonical queries
        std::vector<Pos> todo_unique;
        std::unordered_set<u64> todo_seen;
        for (const Pos& nxt : human_replies_raw) {
            int fc = fast_classify_ai_node(nxt, tb, gk);
            if (fc == 0) {
                u64 ck = pack_canonical(nxt);
                if (todo_seen.insert(ck).second) todo_unique.push_back(nxt);
            }
        }

        // 3. Solve unresolved batch in parallel with TB5-accelerated AO*!
        double td0 = now_sec();
        int nd = 0, nw = 0;
        if (!todo_unique.empty()) {
            if (!solve_batch(todo_unique, nd, nw)) return false;
            total_ao_solved += todo_unique.size();
        }

        // 4. Build next BFS frontier strictly from exact DRAW (>=6-men / castle!=0) replies!
        std::vector<Pos> next_frontier;
        int dep_draw = 0, dep_win = 0, dep_tb = 0;
        for (const Pos& nxt : human_replies_raw) {
            int fc = fast_classify_ai_node(nxt, tb, gk);
            if (fc == 2) {
                ++dep_win;
                ++total_pruned_wins;
                continue; // PRUNED! AI forces checkmate!
            }
            if (fc != 1) {
                std::fprintf(stderr, "FATAL: Unresolved reply %s after solve_batch!\n", board_str(nxt).c_str());
                return false;
            }
            if (nxt.castle == 0 && nxt.men() <= tb.max_men && tb.probe(nxt) != TB_ILLEGAL) {
                ++dep_tb;
                ++total_tb5_exits;
                continue; // Exits cleanly into TB!
            }
            ++dep_draw;
            u64 nraw = pack_raw(nxt);
            if (visited_ai.insert(nraw).second) {
                next_frontier.push_back(nxt);
            }
        }

        if (!todo_unique.empty() || depth < 5 || (depth % 5) == 0 || next_frontier.empty()) {
            std::printf("  dep=%2d | front=%5zu  ao_queries=%4zu (D=%d W=%d, %.2fs) | next_D=%5zu  pruned_W=%5d  tb5=%4d | cum_draw=%zu  wins=%zu  safe=%zu\n",
                depth, frontier.size(), todo_unique.size(), nd, nw, now_sec() - td0,
                next_frontier.size(), dep_win, dep_tb,
                exact_draw_policy.size(), gk.ai_win_move.size(), gk.human_safe_move.size());
            std::fflush(stdout);
        }

        // Periodic checkpoint on long depths
        if ((depth % 10) == 9 && !todo_unique.empty()) {
            gk.save_binary(wins_path, safe_path);
        }

        frontier.swap(next_frontier);
        ++depth;
    }

    if (!save_claim_exact(out_claim_path, cert, root_outcome, exact_draw_policy)) {
        std::fprintf(stderr, "FATAL: Failed to save %s\n", out_claim_path.c_str());
        return false;
    }
    gk.save_binary(wins_path, safe_path);

    std::printf("FINISHED %s in %.2fs | exact_draw_states=%zu (was %zu) | ao_solved=%llu | pruned_blunder_edges=%llu | tb5_exits=%llu\n",
        cert.name.c_str(), now_sec() - tc0, exact_draw_policy.size(), cert.policy.size(),
        (unsigned long long)total_ao_solved, (unsigned long long)total_pruned_wins,
        (unsigned long long)total_tb5_exits);
    std::fflush(stdout);
    return true;
}

} // namespace

int main(int argc, char** argv) {
    std::string tb_path = "tb/microchess_tb6.bin";
    std::string proofs_dir = "proofs";
    std::string out_dir = "exact_proofs";
    std::string only_claim = ""; // empty = all; "claim1" = claim1 only; "claim2" = all 11 claim2; or exact stem
    int threads = 8;
    int worker_log2 = 21; // 64 MiB per worker
    double tier1_sec = 5.0;
    double tier2_sec = 180.0;
    bool force = false;
    bool regen = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto next_s = [&]() -> std::string { return (i + 1 < argc) ? argv[++i] : ""; };
        if (a == "--tb") tb_path = next_s();
        else if (a == "--proofs") proofs_dir = next_s();
        else if (a == "--out") out_dir = next_s();
        else if (a == "--only") only_claim = next_s();
        else if (a == "--threads") threads = std::max(1, std::atoi(next_s().c_str()));
        else if (a == "--worker-log2") worker_log2 = std::atoi(next_s().c_str());
        else if (a == "--tier1-sec") tier1_sec = std::atof(next_s().c_str());
        else if (a == "--tier2-sec") tier2_sec = std::atof(next_s().c_str());
        else if (a == "--force") force = true;
        else if (a == "--regen") regen = true;
    }

    double t0 = now_sec();
    fs::create_directories(out_dir);

    std::printf("Loading exact tablebase %s...\n", tb_path.c_str());
    Tablebase tb;
    if (!tb.load(tb_path)) {
        std::fprintf(stderr, "Failed to load tablebase: %s\n", tb_path.c_str());
        return 2;
    }
    std::printf("  Loaded TB%d (%llu entries, %.2f MiB) in %.2fs.\n",
        tb.max_men, (unsigned long long)tb.total_entries,
        static_cast<double>(tb.total_entries) / 1048576.0, now_sec() - t0);

    // Load all 12 old verified certificates (for seeding AND upgrading!)
    std::vector<std::string> cert_files;
    cert_files.push_back((fs::path(proofs_dir) / "claim1_white.txt").string());
    std::vector<std::string> c2_files;
    for (const auto& entry : fs::directory_iterator(proofs_dir)) {
        std::string fn = entry.path().filename().string();
        if (fn.rfind("claim2_after_", 0) == 0 && entry.path().extension() == ".txt") {
            c2_files.push_back(entry.path().string());
        }
    }
    std::sort(c2_files.begin(), c2_files.end());
    for (const auto& s : c2_files) cert_files.push_back(s);

    std::vector<OldCert> certs;
    certs.reserve(cert_files.size());
    for (const auto& cf : cert_files) {
        OldCert oc;
        if (!load_old_cert(cf, oc)) {
            std::fprintf(stderr, "Failed to load old cert: %s\n", cf.c_str());
            return 3;
        }
        certs.push_back(std::move(oc));
    }
    std::printf("Loaded %zu verified weak-draw certificates in %.2fs.\n", certs.size(), now_sec() - t0);

    // Sort Claim 2 branches smallest-first after Claim 1 so cheap branches seed global knowledge fast!
    if (certs.size() > 2) {
        std::sort(certs.begin() + 1, certs.end(), [](const OldCert& a, const OldCert& b) {
            return a.policy.size() < b.policy.size();
        });
    }

    std::string wins_path = (fs::path(out_dir) / "exact_ai_wins.bin").string();
    std::string safe_path = (fs::path(out_dir) / "exact_human_safe.bin").string();

    GlobalKnowledge gk(25); // 256 MiB lock-free SharedProvenTable
    gk.load_binary_if_exists(wins_path, safe_path);
    seed_from_old_certs(certs, tb, gk);

    for (auto& cert : certs) {
        bool want = false;
        if (only_claim.empty() || only_claim == "all") want = true;
        else if (only_claim == "claim1" && cert.name == "claim1_white") want = true;
        else if (only_claim == "claim2" && cert.name.rfind("claim2_", 0) == 0) want = true;
        else if (only_claim == cert.name) want = true;
        if (!want) continue;

        std::string out_claim = (fs::path(out_dir) / ("exact_" + cert.name + ".bin")).string();
        if (!force && fs::exists(out_claim)) {
            std::printf("\nSkipping %s (already exists: %s; use --force to rerun)\n",
                cert.name.c_str(), out_claim.c_str());
            continue;
        }
        if (regen) {
            std::printf("\n[Regen] Solving fresh TB6-simplified AI>=Draw policy for %s...\n", cert.name.c_str());
            std::fflush(stdout);
            SharedProvenTable empty_shared(16); // fresh table so we get a clean TB6-native policy!
            FastAOWorker rw(25, tb, empty_shared);
            double tr0 = now_sec();
            auto rout = rw.solve(cert.root, true, 120.0, false);
            if (rout != FastAOWorker::PROVEN) {
                std::fprintf(stderr, "FATAL: --regen failed on %s (%s)\n", cert.name.c_str(), rw.stop_reason().c_str());
                return 4;
            }
            std::vector<std::pair<u64, u16>> cmoves;
            std::vector<u64> skeys;
            if (!rw.extract_safe_witness(cmoves, skeys)) {
                std::fprintf(stderr, "FATAL: --regen extract_safe_witness failed on %s\n", cert.name.c_str());
                return 4;
            }
            // Convert canonical policy into raw policy by unrolling from cert.root!
            std::unordered_map<u64, u16> cmap(cmoves.begin(), cmoves.end());
            cert.policy.clear();
            std::unordered_set<u64> vis_raw;
            std::vector<Pos> q;
            vis_raw.insert(pack_raw(cert.root));
            q.push_back(cert.root);
            for (size_t qi = 0; qi < q.size(); ++qi) {
                Pos u = q[qi];
                if (u.castle == 0 && u.men() <= tb.max_men && tb.probe(u) != TB_ILLEGAL) continue;
                if (cannot_be_mated(u, true)) continue;
                Move ums[MAX_MOVES];
                if (generate_moves(u, ums) == 0) continue;
                bool mir = false;
                u64 ck = pack_canonical(u, &mir);
                auto it = cmap.find(ck);
                if (it == cmap.end()) {
                    std::fprintf(stderr, "FATAL: --regen missing move at %s\n", board_str(u).c_str());
                    return 4;
                }
                u16 raw_mv = mir ? mirror_move_enc(it->second) : it->second;
                cert.policy[pack_raw(u)] = raw_mv;
                Move am{};
                if (!find_move_by_enc(u, raw_mv, am)) return 4;
                Pos w = apply_move(u, am);
                if (w.castle == 0 && w.men() <= tb.max_men && tb.probe(w) != TB_ILLEGAL) continue;
                Move hms[MAX_MOVES];
                int hn = generate_moves(w, hms);
                for (int i = 0; i < hn; ++i) {
                    Pos nxt = apply_move(w, hms[i]);
                    if (vis_raw.insert(pack_raw(nxt)).second) q.push_back(nxt);
                }
            }
            std::printf("[Regen] Built fresh TB6-simplified policy for %s: %zu raw >=7-men states in %.2fs!\n",
                cert.name.c_str(), cert.policy.size(), now_sec() - tr0);
            std::fflush(stdout);
        }
        if (!upgrade_one_claim(cert, tb, gk, threads, worker_log2, tier1_sec, tier2_sec,
                               out_claim, wins_path, safe_path)) {
            std::fprintf(stderr, "FAILED upgrading %s!\n", cert.name.c_str());
            return 4;
        }
    }

    std::printf("\nComputing & verifying exact acyclic DTMs for all %zu AI_WIN states...\n", gk.ai_win_move.size());
    std::fflush(stdout);
    if (!compute_and_verify_win_dtms(tb, gk)) {
        return 5;
    }
    if (!gk.save_binary(wins_path, safe_path)) {
        std::fprintf(stderr, "Failed saving final global witnesses!\n");
        return 6;
    }

    std::printf("\nALL REQUESTED CLAIMS UPGRADED SUCCESSFULLY in %.2fs!\n", now_sec() - t0);
    std::printf("  exact_ai_wins.bin    : %zu states (%.2f MiB)\n",
        gk.ai_win_move.size(), static_cast<double>(fs::file_size(wins_path)) / 1048576.0);
    std::printf("  exact_human_safe.bin : %zu states (%.2f MiB)\n",
        gk.human_safe_move.size(), static_cast<double>(fs::file_size(safe_path)) / 1048576.0);
    return 0;
}
