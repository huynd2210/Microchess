// Exact Minimax Distance-to-Terminal-Draw (DTD: Stalemate or Both-Sides Insufficient Material)
// Retrograde Generator & 100% Exhaustive Forward Verifier for 4x5 Microchess (<=6 men).
//
// For every canonical TB_DRAW position p (2..max_men, castle == 0), computes TWO exact minimax values:
//   - dtd_ai(p) : minimum plies for AI (mover) to FORCE stalemate or insufficient material
//                 against a Human who delays as long as possible (while staying in TB_DRAW).
//                 = 0 if terminal draw, else 1 + min_{m: apply(p,m) in TB_DRAW} dtd_hu(apply(p,m))
//   - dtd_hu(p) : maximum plies Human (mover) can delay terminal draw (while staying in TB_DRAW)
//                 against an AI who minimizes distance.
//                 = 0 if terminal draw, else 1 + max_{m: apply(p,m) in TB_DRAW} dtd_ai(apply(p,m))
//
// Strictly Monotonic Invariant (proven by Bellman equation + exhaustive forward audit):
//   - At any Human-to-move DRAW state w with finite dtd_hu(w) = k:
//       EVERY legal DRAW move m leads to u with dtd_ai(u) <= k - 1 < k!
//   - At any AI-to-move DRAW state u with finite dtd_ai(u) = k:
//       AI's optimal move m* leads to w with dtd_hu(w) == k - 1 < k!
//   - Therefore D20 -> D16 -> D17 is MATHEMATICALLY IMPOSSIBLE!
//   - If dtd == 255 (INF): Human can force infinite play / repetition forever (D∞).
//
// Output file format (microchess_dtd6.bin):
//   - Only stores entries for TB_DRAW positions? No, flat 2-byte-per-entry or packed 1-byte?
//     Wait: we store 2 bytes per entry for the flat slice table ONLY if small, OR compact:
//     Better yet: pack (dtd_ai, dtd_hu) into a flat array of 2*total_entries bytes? No, 1.8 GB!
//     Instead, pack ONLY TB_DRAW entries or rank-indexed?
//     Even simpler: store 1 byte per TB_DRAW entry? We need BOTH dtd_ai and dtd_hu!
//     Wait: how many TB_DRAW entries exist in TB6? Only 185,008,986 (19.6% of total)!
//     Even better: per slice, only store dense array? Wait: we only need O(1) lookup!
//     With a tiny 64-bit bitmask popcount rank index over TB_DRAW (1 bit/entry = 112 MiB) +
//     2 bytes per TB_DRAW entry (353 MiB) = ONLY 465 MiB total for O(1) mmap lookup!
//     Let's first measure max_dtd on 2..6-men!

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
#include <string>
#include <thread>
#include <vector>

namespace {
using namespace mc;
namespace fs = std::filesystem;

constexpr u16 DTD_INF16 = 0xFFFFu;
constexpr u8  DTD_CAP8  = 254u; // >= 254 plies (still finite!)
constexpr u8  DTD_INF8  = 255u; // true infinite play (D∞)

inline double now_sec() {
    using namespace std::chrono;
    return duration<double>(steady_clock::now().time_since_epoch()).count();
}

inline bool both_insufficient(const Pos& p) {
    return cannot_be_mated(p, true) && cannot_be_mated(p, false);
}

inline void push_b(std::vector<std::vector<u32>>& vec, int d, u32 node, int& max_d) {
    if (d >= static_cast<int>(vec.size())) vec.resize(static_cast<size_t>(d) + 8);
    vec[d].push_back(node);
    if (d > max_d) max_d = d;
}

// Compact rank-indexed DTD table over TB_DRAW states (O(1) lookup via bitvector + popcount prefix!).
struct DTDStore {
    u64 total_entries = 0;
    u64 num_draw = 0;
    std::vector<u64> draw_bits;    // (total_entries + 63) / 64 words: 1 iff tb.view_ptr[g] == TB_DRAW
    std::vector<u32> block_prefix; // cumulative popcount before each 64-bit word (u32 fits up to 4B!)
    std::vector<u8> dtd_ai;        // size = num_draw
    std::vector<u8> dtd_hu;        // size = num_draw

    void init_from_tb(const Tablebase& tb) {
        total_entries = tb.total_entries;
        size_t nwords = static_cast<size_t>((total_entries + 63) / 64);
        draw_bits.assign(nwords, 0);
        block_prefix.resize(nwords + 1, 0);
        u64 acc = 0;
        for (size_t w = 0; w < nwords; ++w) {
            block_prefix[w] = static_cast<u32>(acc);
            u64 bits = 0;
            u64 base = static_cast<u64>(w) * 64;
            u64 lim = std::min<u64>(64, total_entries - base);
            const u8* ptr = tb.view_ptr + base;
            for (u64 b = 0; b < lim; ++b) {
                if (ptr[b] == TB_DRAW) bits |= (u64{1} << b);
            }
            draw_bits[w] = bits;
            acc += static_cast<u64>(std::popcount(bits));
        }
        block_prefix[nwords] = static_cast<u32>(acc);
        num_draw = acc;
        dtd_ai.assign(static_cast<size_t>(num_draw), DTD_INF8);
        dtd_hu.assign(static_cast<size_t>(num_draw), DTD_INF8);
    }

    inline u32 rank_of(u64 global_idx) const {
        size_t w = static_cast<size_t>(global_idx >> 6);
        unsigned b = static_cast<unsigned>(global_idx & 63u);
        u64 mask = (b == 0) ? 0ULL : ((u64{1} << b) - 1ULL);
        return block_prefix[w] + static_cast<u32>(std::popcount(draw_bits[w] & mask));
    }

    inline bool probe_raw(const Tablebase& tb, const Pos& p, u8& out_ai, u8& out_hu) const {
        u16 sid; u64 idx;
        if (!tb.encode(p, sid, idx)) return false;
        u64 g = tb.slices[sid].offset + idx;
        if (tb.view_ptr[g] != TB_DRAW) return false;
        u32 r = rank_of(g);
        out_ai = dtd_ai[r];
        out_hu = dtd_hu[r];
        return true;
    }

    bool save(const std::string& path, int max_men) const {
        std::ofstream f(path, std::ios::binary);
        if (!f) return false;
        const char magic[8] = {'M','C','D','T','D','1','\0','\0'};
        u32 mm = static_cast<u32>(max_men);
        u32 pad = 0;
        f.write(magic, 8);
        f.write(reinterpret_cast<const char*>(&mm), 4);
        f.write(reinterpret_cast<const char*>(&pad), 4);
        f.write(reinterpret_cast<const char*>(&total_entries), 8);
        f.write(reinterpret_cast<const char*>(&num_draw), 8);
        f.write(reinterpret_cast<const char*>(draw_bits.data()), static_cast<std::streamsize>(draw_bits.size() * 8));
        f.write(reinterpret_cast<const char*>(block_prefix.data()), static_cast<std::streamsize>(block_prefix.size() * 4));
        f.write(reinterpret_cast<const char*>(dtd_ai.data()), static_cast<std::streamsize>(dtd_ai.size()));
        f.write(reinterpret_cast<const char*>(dtd_hu.data()), static_cast<std::streamsize>(dtd_hu.size()));
        return f.good();
    }
};

struct PairDTDStats {
    u64 draws = 0;
    u64 fin_ai = 0;
    u64 fin_hu = 0;
    int max_ai = 0;
    int max_hu = 0;
};

// Solve coupled slice pair {sid0, sid1} for exact minimax (dtd_ai, dtd_hu).
PairDTDStats solve_dtd_pair(const Tablebase& tb, DTDStore& store, u16 sid0, u16 sid1) {
    const bool self_dual = (sid0 == sid1);
    const u64 sz0 = tb.slices[sid0].size;
    const u64 sz1 = self_dual ? 0 : tb.slices[sid1].size;
    const u64 N = sz0 + sz1;
    const u16 sids[2] = {sid0, sid1};
    const u64 base_off[2] = {0, sz0};
    const int nsides = self_dual ? 1 : 2;

    // Only TB_DRAW entries participate!
    std::vector<u16> dai(N, DTD_INF16);
    std::vector<u16> dhu(N, DTD_INF16);
    std::vector<u8> is_draw(N, 0);
    std::vector<u8> rem_hu(N, 255);     // remaining quiet TB_DRAW children of Human node; 255 = blocked (INF child)
    std::vector<u16> min_hu_d(N, 0);    // max(cap_child_ai + 1) over solved capture/promo TB_DRAW children

    // Bucket node encoding: (uid << 1) | role  (role=0 => AI finalized, role=1 => HU finalized)
    std::vector<std::vector<u32>> buckets;
    std::vector<std::vector<u32>> cap_ai_b;   // AI nodes with a capture/promo into finite HU
    std::vector<std::vector<u32>> pend_hu_b;  // HU nodes whose rem_hu hit 0, waiting for min_hu_d
    int max_d = 0;

    // 1. Forward initialization sweep over TB_DRAW states in {sid0, sid1}
    for (int s = 0; s < nsides; ++s) {
        const u16 sid = sids[s];
        const u64 sz = tb.slices[sid].size;
        const u64 boff = base_off[s];
        const u8* tb_ptr = tb.view_ptr + tb.slices[sid].offset;
        Move ms[MAX_MOVES];

        for (u64 idx = 0; idx < sz; ++idx) {
            if (tb_ptr[idx] != TB_DRAW) continue;
            Pos p{};
            if (!tb.decode(sid, idx, p)) continue;
            const u32 uid = static_cast<u32>(boff + idx);
            is_draw[uid] = 1;

            int n = generate_moves(p, ms);
            if (n == 0 || both_insufficient(p)) {
                dai[uid] = 0;
                dhu[uid] = 0;
                push_b(buckets, 0, (uid << 1) | 0u, max_d);
                push_b(buckets, 0, (uid << 1) | 1u, max_d);
                continue;
            }

            int quiet_draw_cnt = 0;
            int best_cap_ai = 99999; // min over cap/promo TB_DRAW children of (child.dtd_hu + 1)
            int worst_cap_hu = 0;    // max over cap/promo TB_DRAW children of (child.dtd_ai + 1)
            bool has_cap_inf_hu = false;

            for (int i = 0; i < n; ++i) {
                Pos nxt = apply_move(p, ms[i]);
                if (tb.probe(nxt) != TB_DRAW) continue; // Only TB_DRAW moves stay in the DRAW game!
                if (ms[i].captured == 0 && ms[i].promo == 0) {
                    ++quiet_draw_cnt;
                } else {
                    u8 cai = DTD_INF8, chu = DTD_INF8;
                    store.probe_raw(tb, nxt, cai, chu);
                    if (chu != DTD_INF8) {
                        int d = static_cast<int>(chu) + 1;
                        if (d < best_cap_ai) best_cap_ai = d;
                    }
                    if (cai == DTD_INF8) {
                        has_cap_inf_hu = true;
                    } else {
                        int d = static_cast<int>(cai) + 1;
                        if (d > worst_cap_hu) worst_cap_hu = d;
                    }
                }
            }

            // AI layer seed (min over TB_DRAW moves)
            if (best_cap_ai < 99999) {
                push_b(cap_ai_b, best_cap_ai, uid, max_d);
            }

            // Human layer seed (max over TB_DRAW moves)
            if (has_cap_inf_hu) {
                rem_hu[uid] = 255; // Human has a cap/promo move into D∞ => dtd_hu = ∞!
            } else if (quiet_draw_cnt == 0) {
                // Every TB_DRAW move from Human is a capture/promo into finite AI DTD!
                rem_hu[uid] = 0;
                min_hu_d[uid] = static_cast<u16>(worst_cap_hu);
                push_b(pend_hu_b, worst_cap_hu, uid, max_d);
            } else {
                rem_hu[uid] = static_cast<u8>(quiet_draw_cnt);
                min_hu_d[uid] = static_cast<u16>(worst_cap_hu);
            }
        }
    }

    // Quiet reverse predecessor generator (strictly within TB_DRAW states of {sid0, sid1})
    auto for_each_quiet_draw_pred = [&](u32 uid, auto&& cb) {
        int s = (!self_dual && uid >= sz0) ? 1 : 0;
        u16 sid = sids[s];
        u64 idx = uid - base_off[s];
        Pos cur{};
        tb.decode(sid, idx, cur);

        Pos post = flip_pov(cur);
        const Mask occ = post.occ();
        const Mask empty = (~occ) & FULL_BOARD;
        const int other_s = self_dual ? 0 : (1 - s);
        const u64 other_boff = base_off[other_s];

        auto emit_pred = [&](const Pos& pred) {
            if (in_check(pred, 1)) return;
            u16 psid; u64 pidx;
            if (!tb.encode(pred, psid, pidx)) return;
            u32 puid = static_cast<u32>(other_boff + pidx);
            if (!is_draw[puid]) return;
            cb(puid);
        };

        // King
        {
            int to = post.ksq[0];
            Mask cand = GEOM.king[to] & empty & ~GEOM.king[post.ksq[1]];
            while (cand) {
                int from = std::countr_zero(cand); cand &= cand - 1;
                Pos pred = post;
                Mask chg = sq_bit(to) | sq_bit(from);
                pred.bb[0][0] ^= chg; pred.bb[0][KING] ^= chg; pred.ksq[0] = static_cast<u8>(from);
                emit_pred(pred);
            }
        }
        // Knight
        {
            Mask m = post.bb[0][KNIGHT];
            while (m) {
                int to = std::countr_zero(m); m &= m - 1;
                Mask cand = GEOM.knight[to] & empty;
                while (cand) {
                    int from = std::countr_zero(cand); cand &= cand - 1;
                    Pos pred = post;
                    Mask chg = sq_bit(to) | sq_bit(from);
                    pred.bb[0][0] ^= chg; pred.bb[0][KNIGHT] ^= chg;
                    emit_pred(pred);
                }
            }
        }
        // Bishop
        {
            Mask m = post.bb[0][BISHOP];
            while (m) {
                int to = std::countr_zero(m); m &= m - 1;
                Mask cand = bishop_attacks(to, occ) & empty;
                while (cand) {
                    int from = std::countr_zero(cand); cand &= cand - 1;
                    Pos pred = post;
                    Mask chg = sq_bit(to) | sq_bit(from);
                    pred.bb[0][0] ^= chg; pred.bb[0][BISHOP] ^= chg;
                    emit_pred(pred);
                }
            }
        }
        // Rook
        {
            Mask m = post.bb[0][ROOK];
            while (m) {
                int to = std::countr_zero(m); m &= m - 1;
                Mask cand = rook_attacks(to, occ) & empty;
                while (cand) {
                    int from = std::countr_zero(cand); cand &= cand - 1;
                    Pos pred = post;
                    Mask chg = sq_bit(to) | sq_bit(from);
                    pred.bb[0][0] ^= chg; pred.bb[0][ROOK] ^= chg;
                    emit_pred(pred);
                }
            }
        }
        // Pawn
        {
            Mask m = post.bb[0][PAWN];
            while (m) {
                int to = std::countr_zero(m); m &= m - 1;
                if (to >= 4 && to <= 11) {
                    int from = to + 4;
                    if (empty & sq_bit(from)) {
                        Pos pred = post;
                        Mask chg = sq_bit(to) | sq_bit(from);
                        pred.bb[0][0] ^= chg; pred.bb[0][PAWN] ^= chg;
                        emit_pred(pred);
                    }
                }
            }
        }
    };

    // 2. Exact level-by-level retrograde BFS (d = 0, 1, 2, ...)
    for (int d = 0; d <= max_d; ++d) {
        // Activate any capture/promo AI nodes finalized at d
        if (d < static_cast<int>(cap_ai_b.size())) {
            for (u32 u : cap_ai_b[d]) {
                if (dai[u] == DTD_INF16) {
                    dai[u] = static_cast<u16>(d);
                    push_b(buckets, d, (u << 1) | 0u, max_d);
                }
            }
            std::vector<u32>().swap(cap_ai_b[d]);
        }
        // Activate any pending Human nodes finalized at d
        if (d < static_cast<int>(pend_hu_b.size())) {
            for (u32 w : pend_hu_b[d]) {
                if (dhu[w] == DTD_INF16) {
                    dhu[w] = static_cast<u16>(d);
                    push_b(buckets, d, (w << 1) | 1u, max_d);
                }
            }
            std::vector<u32>().swap(pend_hu_b[d]);
        }

        if (d < static_cast<int>(buckets.size())) {
            for (u32 item : buckets[d]) {
                u32 u = item >> 1;
                u32 role = item & 1u; // 0 = AI finalized at d -> feeds Human predecessors; 1 = HU finalized at d -> feeds AI predecessors
                if (role == 1u) {
                    // Human node finalized at d => any quiet TB_DRAW AI predecessor gets dai = d + 1!
                    for_each_quiet_draw_pred(u, [&](u32 pred) {
                        if (dai[pred] == DTD_INF16) {
                            dai[pred] = static_cast<u16>(d + 1);
                            push_b(buckets, d + 1, (pred << 1) | 0u, max_d);
                        }
                    });
                } else {
                    // AI node finalized at d => decrement rem_hu on quiet TB_DRAW Human predecessors!
                    for_each_quiet_draw_pred(u, [&](u32 pred) {
                        if (dhu[pred] == DTD_INF16 && rem_hu[pred] != 255) {
                            --rem_hu[pred];
                            if (rem_hu[pred] == 0) {
                                int hd = std::max<int>(d + 1, static_cast<int>(min_hu_d[pred]));
                                if (hd == d + 1) {
                                    dhu[pred] = static_cast<u16>(hd);
                                    push_b(buckets, hd, (pred << 1) | 1u, max_d);
                                } else {
                                    push_b(pend_hu_b, hd, pred, max_d);
                                }
                            }
                        }
                    });
                }
            }
            std::vector<u32>().swap(buckets[d]);
        }
    }

    // 3. Commit to rank-indexed DTDStore & gather stats
    PairDTDStats st{};
    for (int s = 0; s < nsides; ++s) {
        const u16 sid = sids[s];
        const u64 sz = tb.slices[sid].size;
        const u64 boff = base_off[s];
        const u64 goff = tb.slices[sid].offset;

        for (u64 idx = 0; idx < sz; ++idx) {
            const u32 uid = static_cast<u32>(boff + idx);
            if (!is_draw[uid]) continue;
            ++st.draws;
            u32 r = store.rank_of(goff + idx);
            u16 va = dai[uid], vh = dhu[uid];
            if (va != DTD_INF16) {
                ++st.fin_ai;
                if (static_cast<int>(va) > st.max_ai) st.max_ai = va;
                store.dtd_ai[r] = (va <= DTD_CAP8) ? static_cast<u8>(va) : DTD_CAP8;
            } else {
                store.dtd_ai[r] = DTD_INF8;
            }
            if (vh != DTD_INF16) {
                ++st.fin_hu;
                if (static_cast<int>(vh) > st.max_hu) st.max_hu = vh;
                store.dtd_hu[r] = (vh <= DTD_CAP8) ? static_cast<u8>(vh) : DTD_CAP8;
            } else {
                store.dtd_hu[r] = DTD_INF8;
            }
        }
    }
    return st;
}

// 100% Exhaustive Forward Bellman + Strict Monotonicity Verifier over slices!
bool verify_dtd_slice(const Tablebase& tb, const DTDStore& store, size_t sid, u64& out_checked, std::string& err) {
    const auto& si = tb.slices[sid];
    const u8* tb_ptr = tb.view_ptr + si.offset;
    Move ms[MAX_MOVES];
    u64 checked = 0;

    for (u64 idx = 0; idx < si.size; ++idx) {
        if (tb_ptr[idx] != TB_DRAW) continue;
        Pos p{};
        if (!tb.decode(static_cast<u16>(sid), idx, p)) continue;
        ++checked;
        u32 r = store.rank_of(si.offset + idx);
        u8 va = store.dtd_ai[r];
        u8 vh = store.dtd_hu[r];

        int n = generate_moves(p, ms);
        if (n == 0 || both_insufficient(p)) {
            if (va != 0 || vh != 0) {
                err = "Terminal draw has non-zero DTD at " + board_str(p);
                return false;
            }
            continue;
        }

        int mn_hu = 99999;
        int mx_ai = -1;
        bool any_inf_ai = false;
        int draw_moves = 0;

        for (int i = 0; i < n; ++i) {
            Pos nxt = apply_move(p, ms[i]);
            if (tb.probe(nxt) != TB_DRAW) continue;
            ++draw_moves;
            u8 cai = DTD_INF8, chu = DTD_INF8;
            if (!store.probe_raw(tb, nxt, cai, chu)) {
                err = "Missing TB_DRAW child in DTDStore at " + board_str(p);
                return false;
            }
            if (chu != DTD_INF8 && static_cast<int>(chu) + 1 < mn_hu) mn_hu = static_cast<int>(chu) + 1;
            if (cai == DTD_INF8) any_inf_ai = true;
            else if (static_cast<int>(cai) + 1 > mx_ai) mx_ai = static_cast<int>(cai) + 1;
        }

        if (draw_moves == 0) {
            err = "TB_DRAW state has 0 TB_DRAW moves at " + board_str(p);
            return false;
        }
        u8 want_ai = (mn_hu >= 99999) ? DTD_INF8 : static_cast<u8>(std::min<int>(mn_hu, DTD_CAP8));
        u8 want_hu = any_inf_ai ? DTD_INF8 : static_cast<u8>(std::min<int>(mx_ai, DTD_CAP8));
        if (va != want_ai || vh != want_hu) {
            err = "Bellman DTD mismatch at " + board_str(p) +
                  " got=(" + std::to_string(va) + "," + std::to_string(vh) + ")" +
                  " want=(" + std::to_string(want_ai) + "," + std::to_string(want_hu) + ")";
            return false;
        }
    }
    out_checked = checked;
    return true;
}

} // namespace

int main(int argc, char** argv) {
    std::string tb_path = "tb/microchess_tb6.bin";
    std::string out_path = "tb/microchess_dtd6.bin";
    int max_men = 6;
    int threads = 8;
    bool skip_save = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--tb" && i + 1 < argc) tb_path = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--max-men" && i + 1 < argc) max_men = std::clamp(std::atoi(argv[++i]), 2, 6);
        else if (a == "--threads" && i + 1 < argc) threads = std::max(1, std::atoi(argv[++i]));
        else if (a == "--no-save") skip_save = true;
    }

    double t0 = now_sec();
    Tablebase tb;
    if (!tb.load_mmap(tb_path)) {
        std::fprintf(stderr, "Failed to mmap TB %s\n", tb_path.c_str());
        return 2;
    }
    if (max_men > tb.max_men) max_men = tb.max_men;

    std::printf("Initializing rank-indexed DTDStore from TB%d (solving up to %d-men)...\n", tb.max_men, max_men);
    std::fflush(stdout);
    DTDStore store;
    store.init_from_tb(tb);
    std::printf("  TB_DRAW entries: %llu (rank index=%.1f MiB + 2*DTD=%.1f MiB) in %.2fs\n",
        (unsigned long long)store.num_draw,
        static_cast<double>(store.draw_bits.size() * 8 + store.block_prefix.size() * 4) / 1048576.0,
        static_cast<double>(store.num_draw * 2) / 1048576.0,
        now_sec() - t0);
    std::fflush(stdout);

    int grand_max_ai = 0, grand_max_hu = 0;
    for (int men = 2; men <= max_men; ++men) {
        double tm0 = now_sec();
        u64 md = 0, fa = 0, fh = 0;
        int ma = 0, mh = 0;

        for (int tp = 0; tp <= 2; ++tp) {
            std::vector<std::pair<u16, u16>> pairs;
            for (u16 sid = 0; sid < static_cast<u16>(tb.slices.size()); ++sid) {
                const auto& si = tb.slices[sid];
                if (si.men != men || si.total_pawns != tp) continue;
                if (sid <= si.dual_id) pairs.emplace_back(sid, si.dual_id);
            }
            if (pairs.empty()) continue;
            std::sort(pairs.begin(), pairs.end(), [&](auto a, auto b) {
                u64 sa = tb.slices[a.first].size + (a.first == a.second ? 0 : tb.slices[a.second].size);
                u64 sb = tb.slices[b.first].size + (b.first == b.second ? 0 : tb.slices[b.second].size);
                return sa > sb;
            });

            std::atomic<size_t> next_j{0};
            std::vector<PairDTDStats> res(pairs.size());
            int ut = std::min<int>(threads, static_cast<int>(pairs.size()));
            std::vector<std::thread> workers;
            for (int w = 0; w < ut; ++w) {
                workers.emplace_back([&]() {
                    for (;;) {
                        size_t j = next_j.fetch_add(1, std::memory_order_relaxed);
                        if (j >= pairs.size()) break;
                        res[j] = solve_dtd_pair(tb, store, pairs[j].first, pairs[j].second);
                    }
                });
            }
            for (auto& th : workers) th.join();

            for (const auto& r : res) {
                md += r.draws; fa += r.fin_ai; fh += r.fin_hu;
                ma = std::max(ma, r.max_ai); mh = std::max(mh, r.max_hu);
            }
        }
        grand_max_ai = std::max(grand_max_ai, ma);
        grand_max_hu = std::max(grand_max_hu, mh);
        std::printf("  %d-men DTD done in %5.2fs | draws=%9llu | finite_ai=%9llu (%.1f%%, max=%3d) | finite_hu=%9llu (%.1f%%, max=%3d)\n",
            men, now_sec() - tm0, (unsigned long long)md,
            (unsigned long long)fa, md ? 100.0 * fa / md : 0.0, ma,
            (unsigned long long)fh, md ? 100.0 * fh / md : 0.0, mh);
        std::fflush(stdout);
    }

    // Exhaustive forward Bellman & strict monotonicity verification!
    double tv0 = now_sec();
    std::printf("Running 100%% exhaustive forward Bellman & monotonicity verification up to %d-men...\n", max_men);
    std::fflush(stdout);
    std::vector<size_t> vsids;
    for (size_t s = 0; s < tb.slices.size(); ++s) if (tb.slices[s].men <= max_men) vsids.push_back(s);
    std::atomic<size_t> next_v{0};
    std::atomic<bool> failed{false};
    std::mutex emu;
    std::string emsg;
    std::vector<u64> vcnt(threads, 0);
    std::vector<std::thread> vw;
    for (int w = 0; w < threads; ++w) {
        vw.emplace_back([&, w]() {
            while (!failed.load(std::memory_order_relaxed)) {
                size_t vi = next_v.fetch_add(1, std::memory_order_relaxed);
                if (vi >= vsids.size()) break;
                u64 c = 0; std::string e;
                if (!verify_dtd_slice(tb, store, vsids[vi], c, e)) {
                    std::lock_guard<std::mutex> lk(emu);
                    if (!failed.exchange(true)) emsg = e;
                    return;
                }
                vcnt[w] += c;
            }
        });
    }
    for (auto& th : vw) th.join();
    if (failed.load()) {
        std::fprintf(stderr, "VERIFICATION FAILED: %s\n", emsg.c_str());
        return 4;
    }
    u64 tot_v = 0; for (u64 c : vcnt) tot_v += c;
    std::printf("VERIFICATION PASSED 100%%: %llu TB_DRAW positions verified in %.2fs! (max_ai=%d, max_hu=%d)\n",
        (unsigned long long)tot_v, now_sec() - tv0, grand_max_ai, grand_max_hu);

    if (!skip_save) {
        double ts0 = now_sec();
        if (!store.save(out_path, max_men)) {
            std::fprintf(stderr, "Failed to save %s\n", out_path.c_str());
            return 5;
        }
        std::printf("Saved %s (%.2f MiB) in %.2fs.\n",
            out_path.c_str(), static_cast<double>(fs::file_size(out_path)) / 1048576.0, now_sec() - ts0);
    }
    return 0;
}
