// Exact <=5-piece WDL + DTM Retrograde Tablebase Generator & Verifier for 4x5 Microchess.
//
// Builds all canonical legal 2..5-piece positions (castle == 0) bottom-up by (men, total_pawns),
// solving independent coupled slice pairs {S, S^T} in parallel across CPU threads, then runs
// an exhaustive forward Bellman-equation verifier over 100% of all entries before saving.

#include "tb_lookup.hpp"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

namespace {
using namespace mc;
namespace fs = std::filesystem;

constexpr u16 UNKNOWN16 = 0xFFFEu;
constexpr u16 ILLEGAL16 = 0xFFFFu;
constexpr u16 DRAW16    = 0xFFFDu;

inline double now_sec() {
    using namespace std::chrono;
    return duration<double>(steady_clock::now().time_since_epoch()).count();
}

inline void push_bucket(std::vector<std::vector<u32>>& vec, int d, u32 uid, int& max_d) {
    if (d >= static_cast<int>(vec.size())) vec.resize(static_cast<size_t>(d) + 8);
    vec[d].push_back(uid);
    if (d > max_d) max_d = d;
}

struct PairStats {
    u64 legal = 0;
    u64 wins = 0;
    u64 losses = 0;
    u64 draws = 0;
    int max_dtm = 0;
    u64 max_dtm_slice = 0;
    u64 max_dtm_idx = 0;
};

// Solve a coupled slice pair {sid0, sid1} (with sid0 == sid1 if self-dual).
// Reads only already-completed earlier waves from tb.data; writes only slices sid0 and sid1.
PairStats solve_pair(Tablebase5& tb, u16 sid0, u16 sid1) {
    const bool self_dual = (sid0 == sid1);
    const u64 sz0 = tb.slices[sid0].size;
    const u64 sz1 = self_dual ? 0 : tb.slices[sid1].size;
    const u64 N = sz0 + sz1;
    const u16 sids[2] = {sid0, sid1};
    const u64 base_off[2] = {0, sz0};

    std::vector<u16> dtm(N, ILLEGAL16);
    std::vector<u8> rem(N, 255);
    std::vector<u16> min_loss_d(N, 0);

    std::vector<std::vector<u32>> buckets;
    std::vector<std::vector<u32>> cap_win_b;
    std::vector<std::vector<u32>> pend_loss_b;
    int max_d = 0;

    // 1. Forward initialization sweep: classify checkmates, stalemates, captures & promotions.
    const int nsides = self_dual ? 1 : 2;
    for (int s = 0; s < nsides; ++s) {
        const u16 sid = sids[s];
        const u64 sz = tb.slices[sid].size;
        const u64 boff = base_off[s];
        Move ms[MAX_MOVES];

        for (u64 idx = 0; idx < sz; ++idx) {
            Pos p{};
            if (!tb.decode(sid, idx, p)) continue;
            const u32 uid = static_cast<u32>(boff + idx);
            dtm[uid] = UNKNOWN16;

            int n = generate_moves(p, ms);
            if (n == 0) {
                if (in_check(p, 0)) {
                    dtm[uid] = 0;
                    push_bucket(buckets, 0, uid, max_d);
                } else {
                    dtm[uid] = DRAW16;
                }
                continue;
            }

            int quiet_cnt = 0;
            int best_cap_win = 99999;
            int worst_cap_loss = 0;
            bool has_cap_draw = false;

            for (int i = 0; i < n; ++i) {
                if (ms[i].captured == 0 && ms[i].promo == 0) {
                    ++quiet_cnt;
                } else {
                    Pos nxt = apply_move(p, ms[i]);
                    u8 cv = tb.probe(nxt);
                    if (cv == TB_ILLEGAL) {
                        std::fprintf(stderr, "FATAL: Missing sub-TB entry during init for %s -> %s\n",
                            board_str(p).c_str(), board_str(nxt).c_str());
                        std::exit(3);
                    }
                    if (cv == TB_DRAW) {
                        has_cap_draw = true;
                    } else if (tb_is_loss(cv)) {
                        int d = static_cast<int>(cv) + 1;
                        if (d < best_cap_win) best_cap_win = d;
                    } else {
                        int d = static_cast<int>(cv) + 1;
                        if (d > worst_cap_loss) worst_cap_loss = d;
                    }
                }
            }

            if (best_cap_win < 99999) {
                // Guaranteed WIN in at most best_cap_win plies (cannot become LOSS).
                rem[uid] = 255;
                push_bucket(cap_win_b, best_cap_win, uid, max_d);
            } else if (has_cap_draw) {
                // Guaranteed >= DRAW (cannot become LOSS).
                rem[uid] = 255;
            } else if (quiet_cnt == 0) {
                // Every legal move is a capture/promo into WIN! Already exact LOSS(worst_cap_loss).
                rem[uid] = 0;
                min_loss_d[uid] = static_cast<u16>(worst_cap_loss);
                push_bucket(pend_loss_b, worst_cap_loss, uid, max_d);
            } else {
                rem[uid] = static_cast<u8>(quiet_cnt);
                min_loss_d[uid] = static_cast<u16>(worst_cap_loss);
            }
        }
    }

    // Helper: generate all legal quiet non-promoting predecessors of uid and invoke cb(pred_uid).
    auto for_each_quiet_pred = [&](u32 uid, auto&& cb) {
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
            cb(static_cast<u32>(other_boff + pidx));
        };

        // 1. King quiet un-moves
        {
            int to = post.ksq[0];
            Mask cand = GEOM.king[to] & empty & ~GEOM.king[post.ksq[1]];
            while (cand) {
                int from = std::countr_zero(cand);
                cand &= cand - 1;
                Pos pred = post;
                Mask chg = sq_bit(to) | sq_bit(from);
                pred.bb[0][0] ^= chg;
                pred.bb[0][KING] ^= chg;
                pred.ksq[0] = static_cast<u8>(from);
                emit_pred(pred);
            }
        }
        // 2. Knight quiet un-moves
        {
            Mask m = post.bb[0][KNIGHT];
            while (m) {
                int to = std::countr_zero(m);
                m &= m - 1;
                Mask cand = GEOM.knight[to] & empty;
                while (cand) {
                    int from = std::countr_zero(cand);
                    cand &= cand - 1;
                    Pos pred = post;
                    Mask chg = sq_bit(to) | sq_bit(from);
                    pred.bb[0][0] ^= chg;
                    pred.bb[0][KNIGHT] ^= chg;
                    emit_pred(pred);
                }
            }
        }
        // 3. Bishop quiet un-moves
        {
            Mask m = post.bb[0][BISHOP];
            while (m) {
                int to = std::countr_zero(m);
                m &= m - 1;
                Mask cand = bishop_attacks(to, occ) & empty;
                while (cand) {
                    int from = std::countr_zero(cand);
                    cand &= cand - 1;
                    Pos pred = post;
                    Mask chg = sq_bit(to) | sq_bit(from);
                    pred.bb[0][0] ^= chg;
                    pred.bb[0][BISHOP] ^= chg;
                    emit_pred(pred);
                }
            }
        }
        // 4. Rook quiet un-moves
        {
            Mask m = post.bb[0][ROOK];
            while (m) {
                int to = std::countr_zero(m);
                m &= m - 1;
                Mask cand = rook_attacks(to, occ) & empty;
                while (cand) {
                    int from = std::countr_zero(cand);
                    cand &= cand - 1;
                    Pos pred = post;
                    Mask chg = sq_bit(to) | sq_bit(from);
                    pred.bb[0][0] ^= chg;
                    pred.bb[0][ROOK] ^= chg;
                    emit_pred(pred);
                }
            }
        }
        // 5. Pawn quiet un-moves (pawn pushed from -> to = from - 4; valid iff to in 4..11 and from=to+4 empty)
        {
            Mask m = post.bb[0][PAWN];
            while (m) {
                int to = std::countr_zero(m);
                m &= m - 1;
                if (to >= 4 && to <= 11) {
                    int from = to + 4;
                    if (empty & sq_bit(from)) {
                        Pos pred = post;
                        Mask chg = sq_bit(to) | sq_bit(from);
                        pred.bb[0][0] ^= chg;
                        pred.bb[0][PAWN] ^= chg;
                        emit_pred(pred);
                    }
                }
            }
        }
    };

    // 2. Exact level-by-level DTM retrograde BFS (d = 0, 1, 2, ...).
    for (int d = 0; d <= max_d; ++d) {
        if ((d & 1) == 0) {
            // Even d: LOSS(d)
            if (d < static_cast<int>(pend_loss_b.size())) {
                for (u32 u : pend_loss_b[d]) {
                    if (dtm[u] == UNKNOWN16) {
                        dtm[u] = static_cast<u16>(d);
                        push_bucket(buckets, d, u, max_d);
                    }
                }
                std::vector<u32>().swap(pend_loss_b[d]);
            }
            if (d < static_cast<int>(buckets.size())) {
                for (u32 u : buckets[d]) {
                    for_each_quiet_pred(u, [&](u32 pred) {
                        if (dtm[pred] == UNKNOWN16) {
                            dtm[pred] = static_cast<u16>(d + 1);
                            push_bucket(buckets, d + 1, pred, max_d);
                        }
                    });
                }
                std::vector<u32>().swap(buckets[d]);
            }
        } else {
            // Odd d: WIN(d)
            if (d < static_cast<int>(cap_win_b.size())) {
                for (u32 u : cap_win_b[d]) {
                    if (dtm[u] == UNKNOWN16) {
                        dtm[u] = static_cast<u16>(d);
                        push_bucket(buckets, d, u, max_d);
                    }
                }
                std::vector<u32>().swap(cap_win_b[d]);
            }
            if (d < static_cast<int>(buckets.size())) {
                for (u32 u : buckets[d]) {
                    for_each_quiet_pred(u, [&](u32 pred) {
                        if (dtm[pred] == UNKNOWN16 && rem[pred] != 255) {
                            --rem[pred];
                            if (rem[pred] == 0) {
                                int ld = std::max<int>(d + 1, static_cast<int>(min_loss_d[pred]));
                                if (ld == d + 1) {
                                    dtm[pred] = static_cast<u16>(ld);
                                    push_bucket(buckets, ld, pred, max_d);
                                } else {
                                    push_bucket(pend_loss_b, ld, pred, max_d);
                                }
                            }
                        }
                    });
                }
                std::vector<u32>().swap(buckets[d]);
            }
        }
    }

    // 3. Commit finalized bytes to tb.data and collect stats.
    PairStats st{};
    for (int s = 0; s < nsides; ++s) {
        const u16 sid = sids[s];
        const u64 sz = tb.slices[sid].size;
        const u64 boff = base_off[s];
        u8* dst = tb.data.data() + tb.slices[sid].offset;

        for (u64 idx = 0; idx < sz; ++idx) {
            u16 v = dtm[boff + idx];
            if (v == ILLEGAL16) {
                dst[idx] = TB_ILLEGAL;
            } else if (v == UNKNOWN16 || v == DRAW16) {
                dst[idx] = TB_DRAW;
                ++st.legal;
                ++st.draws;
            } else {
                ++st.legal;
                if (v & 1u) {
                    ++st.wins;
                    dst[idx] = (v <= 251) ? static_cast<u8>(v) : TB_WIN_CAP;
                } else {
                    ++st.losses;
                    dst[idx] = (v <= 250) ? static_cast<u8>(v) : TB_LOSS_CAP;
                }
                if (static_cast<int>(v) > st.max_dtm) {
                    st.max_dtm = static_cast<int>(v);
                    st.max_dtm_slice = sid;
                    st.max_dtm_idx = idx;
                }
            }
        }
    }
    return st;
}

// Exhaustive forward Bellman-equation verifier over a range of slices [sid_begin, sid_end).
// Uses ONLY mc::generate_moves, mc::apply_move, and tb.probe — shares zero retrograde logic!
bool verify_slices_range(const Tablebase5& tb, size_t sid_begin, size_t sid_end,
                         u64& out_checked, std::string& err_msg) {
    u64 checked = 0;
    Move ms[MAX_MOVES];
    for (size_t sid = sid_begin; sid < sid_end; ++sid) {
        const SliceInfo& si = tb.slices[sid];
        const u8* ptr = tb.data.data() + si.offset;
        for (u64 idx = 0; idx < si.size; ++idx) {
            Pos p{};
            bool ok = tb.decode(static_cast<u16>(sid), idx, p);
            u8 v = ptr[idx];
            if (!ok) {
                if (v != TB_ILLEGAL) {
                    err_msg = "Illegal pos has non-ILLEGAL byte at slice " + std::to_string(sid);
                    return false;
                }
                continue;
            }
            if (v == TB_ILLEGAL) {
                err_msg = "Legal pos marked ILLEGAL at " + board_str(p);
                return false;
            }
            // Check encode roundtrip
            u16 esid; u64 eidx;
            if (!tb.encode(p, esid, eidx) || esid != sid || eidx != idx) {
                err_msg = "Encode roundtrip mismatch at " + board_str(p);
                return false;
            }
            ++checked;
            int n = generate_moves(p, ms);
            if (n == 0) {
                u8 want = in_check(p, 0) ? 0 : TB_DRAW;
                if (v != want) {
                    err_msg = "Terminal mismatch at " + board_str(p) +
                              " got=" + std::to_string(v) + " want=" + std::to_string(want);
                    return false;
                }
                continue;
            }

            int best_win = 99999;
            int worst_loss = -1;
            bool has_draw = false;
            bool all_child_win = true;

            for (int i = 0; i < n; ++i) {
                Pos nxt = apply_move(p, ms[i]);
                u8 cv = tb.probe(nxt);
                if (cv == TB_ILLEGAL) {
                    err_msg = "Legal child missing from TB at " + board_str(p) + " -> " + board_str(nxt);
                    return false;
                }
                if (cv == TB_DRAW) {
                    has_draw = true;
                    all_child_win = false;
                } else if (tb_is_loss(cv)) {
                    all_child_win = false;
                    int d = static_cast<int>(cv) + 1;
                    if (d < best_win) best_win = d;
                } else {
                    int d = static_cast<int>(cv) + 1;
                    if (d > worst_loss) worst_loss = d;
                }
            }

            u8 want = TB_DRAW;
            if (best_win < 99999) {
                want = (best_win <= 251) ? static_cast<u8>(best_win) : TB_WIN_CAP;
            } else if (!has_draw && all_child_win) {
                want = (worst_loss <= 250) ? static_cast<u8>(worst_loss) : TB_LOSS_CAP;
            } else {
                want = TB_DRAW;
            }

            if (v != want) {
                err_msg = "Bellman mismatch at " + board_str(p) +
                          " got=" + std::to_string(v) + " want=" + std::to_string(want);
                return false;
            }
        }
    }
    out_checked = checked;
    return true;
}

} // namespace

int main(int argc, char** argv) {
    std::string out_path = "tb/microchess_tb6.bin";
    int max_men = 6;
    int threads = 8;
    bool skip_verify = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--max-men" && i + 1 < argc) max_men = std::clamp(std::atoi(argv[++i]), 2, 6);
        else if (a == "--threads" && i + 1 < argc) threads = std::max(1, std::atoi(argv[++i]));
        else if (a == "--no-verify") skip_verify = true;
    }

    double t0 = now_sec();
    Tablebase tb(max_men);
    std::printf("Microchess <=%d-men Retrograde WDL+DTM Tablebase Generator\n", max_men);
    std::printf("  Slices: %zu  Total entries: %llu (%.2f MiB)  Threads: %d\n",
        tb.slices.size(),
        (unsigned long long)tb.total_entries,
        static_cast<double>(tb.total_entries) / 1048576.0,
        threads);
    std::fflush(stdout);

    tb.data.assign(tb.total_entries, TB_ILLEGAL);
    tb.bind_data_view();

    u64 grand_legal = 0, grand_wins = 0, grand_losses = 0, grand_draws = 0;
    int grand_max_dtm = 0;
    u64 grand_max_sid = 0, grand_max_idx = 0;

    // Solve wave by wave: men = 2..max_men, total_pawns = 0..2
    for (int men = 2; men <= max_men; ++men) {
        double tm0 = now_sec();
        u64 men_legal = 0, men_wins = 0, men_losses = 0, men_draws = 0;
        int men_max_dtm = 0;

        for (int tp = 0; tp <= 2; ++tp) {
            // Collect unique coupled pairs {sid0, sid1} in this wave
            std::vector<std::pair<u16, u16>> pairs;
            for (u16 sid = 0; sid < static_cast<u16>(tb.slices.size()); ++sid) {
                const auto& si = tb.slices[sid];
                if (si.men != men || si.total_pawns != tp) continue;
                if (sid <= si.dual_id) {
                    pairs.emplace_back(sid, si.dual_id);
                }
            }
            if (pairs.empty()) continue;

            // Sort largest pairs first for better load balancing across threads
            std::sort(pairs.begin(), pairs.end(), [&](auto a, auto b) {
                u64 sa = tb.slices[a.first].size + (a.first == a.second ? 0 : tb.slices[a.second].size);
                u64 sb = tb.slices[b.first].size + (b.first == b.second ? 0 : tb.slices[b.second].size);
                return sa > sb;
            });

            std::atomic<size_t> next_job{0};
            std::vector<PairStats> results(pairs.size());
            int use_threads = std::min<int>(threads, static_cast<int>(pairs.size()));
            std::vector<std::thread> workers;
            for (int w = 0; w < use_threads; ++w) {
                workers.emplace_back([&]() {
                    while (true) {
                        size_t j = next_job.fetch_add(1, std::memory_order_relaxed);
                        if (j >= pairs.size()) break;
                        results[j] = solve_pair(tb, pairs[j].first, pairs[j].second);
                    }
                });
            }
            for (auto& th : workers) th.join();

            for (const auto& r : results) {
                men_legal += r.legal;
                men_wins += r.wins;
                men_losses += r.losses;
                men_draws += r.draws;
                if (r.max_dtm > men_max_dtm) men_max_dtm = r.max_dtm;
                if (r.max_dtm > grand_max_dtm) {
                    grand_max_dtm = r.max_dtm;
                    grand_max_sid = r.max_dtm_slice;
                    grand_max_idx = r.max_dtm_idx;
                }
            }
        }

        grand_legal += men_legal;
        grand_wins += men_wins;
        grand_losses += men_losses;
        grand_draws += men_draws;
        std::printf("  %d-men done in %5.2fs | legal=%9llu  W=%9llu (%.1f%%)  D=%9llu (%.1f%%)  L=%9llu (%.1f%%)  maxDTM=%d\n",
            men, now_sec() - tm0,
            (unsigned long long)men_legal,
            (unsigned long long)men_wins, men_legal ? 100.0 * men_wins / men_legal : 0.0,
            (unsigned long long)men_draws, men_legal ? 100.0 * men_draws / men_legal : 0.0,
            (unsigned long long)men_losses, men_legal ? 100.0 * men_losses / men_legal : 0.0,
            men_max_dtm);
        std::fflush(stdout);
    }

    Pos longest_pos{};
    tb.decode(static_cast<u16>(grand_max_sid), grand_max_idx, longest_pos);
    std::printf("Generation finished in %.2fs | TOTAL legal=%llu  W=%llu  D=%llu  L=%llu  maxDTM=%d (%s)\n",
        now_sec() - t0,
        (unsigned long long)grand_legal,
        (unsigned long long)grand_wins,
        (unsigned long long)grand_draws,
        (unsigned long long)grand_losses,
        grand_max_dtm,
        board_str(longest_pos).c_str());

    if (grand_max_dtm > 250) {
        std::fprintf(stderr, "WARNING: maxDTM %d exceeded 250 byte cap!\n", grand_max_dtm);
    }

    // Exhaustive forward Bellman verification
    if (!skip_verify) {
        double tv0 = now_sec();
        std::printf("Running 100%% exhaustive forward Bellman verification across all %zu slices...\n", tb.slices.size());
        std::fflush(stdout);

        std::atomic<size_t> next_sid{0};
        std::atomic<bool> failed{false};
        std::mutex err_mu;
        std::string err_msg;
        std::vector<u64> counts(threads, 0);

        std::vector<std::thread> workers;
        for (int w = 0; w < threads; ++w) {
            workers.emplace_back([&, w]() {
                while (!failed.load(std::memory_order_relaxed)) {
                    size_t s = next_sid.fetch_add(1, std::memory_order_relaxed);
                    if (s >= tb.slices.size()) break;
                    u64 c = 0;
                    std::string em;
                    if (!verify_slices_range(tb, s, s + 1, c, em)) {
                        std::lock_guard<std::mutex> lk(err_mu);
                        if (!failed.exchange(true)) err_msg = em;
                        return;
                    }
                    counts[w] += c;
                }
            });
        }
        for (auto& th : workers) th.join();

        if (failed.load()) {
            std::fprintf(stderr, "VERIFICATION FAILED: %s\n", err_msg.c_str());
            return 4;
        }
        u64 total_checked = 0;
        for (u64 c : counts) total_checked += c;
        std::printf("VERIFICATION PASSED 100%%: %llu legal positions verified in %.2fs!\n",
            (unsigned long long)total_checked, now_sec() - tv0);
        if (total_checked != grand_legal) {
            std::fprintf(stderr, "COUNT MISMATCH: checked=%llu != grand_legal=%llu\n",
                (unsigned long long)total_checked, (unsigned long long)grand_legal);
            return 5;
        }
    }

    // Save binary tablebase
    fs::path op(out_path);
    if (op.has_parent_path()) fs::create_directories(op.parent_path());
    double ts0 = now_sec();
    if (!tb.save(out_path)) {
        std::fprintf(stderr, "Failed to save tablebase to %s\n", out_path.c_str());
        return 6;
    }
    std::printf("Saved %s (%.2f MiB) in %.2fs.\n",
        out_path.c_str(), static_cast<double>(fs::file_size(op)) / 1048576.0, now_sec() - ts0);
    return 0;
}
