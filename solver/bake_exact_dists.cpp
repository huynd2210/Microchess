// Bakes 100% exact, strictly-monotonic distances directly into the persisted solution files:
//   1. Tightens exact_ai_wins.bin so dtm_ai(u) == 1 + dtm_hu(apply(u, ai_move)) with ZERO slack & ZERO violations.
//   2. Upgrades all 12 exact_claim*.bin to MCEXC2 format, persisting:
//        - AI draw policy entries:   (u64 raw_key, u16 move_enc, u16 dtd_ai)  [0xFFFF = D∞]
//        - Human draw state entries: (u64 raw_key, u16 dtd_hu)                [0xFFFF = D∞]
//      so any reader / Web UI reads outcome, best_move, M<n>, and D<n>/D∞ directly in O(1)
//      with ZERO runtime search!
//   3. Runs an exhaustive edge-by-edge monotonicity check + 10,000 simulated games verifying
//      strict non-increase on every single ply (D20 -> D16 -> D17 mathematically impossible!).

#include "game.hpp"
#include "tb_lookup.hpp"
#include <algorithm>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <random>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace mc;
namespace fs = std::filesystem;

constexpr u16 DIST_INF16 = 0xFFFFu;
constexpr int DIST_INF   = 1000000;

inline bool both_insufficient(const Pos& p) {
    return cannot_be_mated(p, true) && cannot_be_mated(p, false);
}
inline u16 mirror_move_enc(u16 enc) {
    u8 from = static_cast<u8>((enc & 31u) ^ 3u);
    u8 to   = static_cast<u8>(((enc >> 5) & 31u) ^ 3u);
    return static_cast<u16>(from | (to << 5) | (enc & ~0x3FFu));
}
inline bool find_move_by_enc(const Pos& p, u16 enc, Move& out) {
    Move ms[MAX_MOVES];
    int n = generate_moves(p, ms);
    for (int i = 0; i < n; ++i) if (ms[i].encode() == enc) { out = ms[i]; return true; }
    return false;
}

struct ExactClaim {
    std::string name;
    std::string path;
    Pos root{};
    bool root_white_turn = true;
    bool ai_is_white = true;
    int root_outcome = 1;
    std::unordered_map<u64, u16> draw_policy;
    std::unordered_map<u64, u16> dtd_ai; // raw_key -> u16 (DIST_INF16 = D∞)
    std::unordered_map<u64, u16> dtd_hu; // raw_key -> u16 (DIST_INF16 = D∞)
};

bool load_claim_any(const std::string& path, ExactClaim& ec) {
    std::ifstream f(path, std::ios::binary);
    if (!f) return false;
    char magic[8]{};
    u64 root_raw = 0, n_ai = 0;
    u8 flags = 0, pad[7]{};
    f.read(magic, 8);
    f.read(reinterpret_cast<char*>(&root_raw), 8);
    f.read(reinterpret_cast<char*>(&flags), 1);
    f.read(reinterpret_cast<char*>(pad), 7);
    f.read(reinterpret_cast<char*>(&n_ai), 8);
    if (!f) return false;

    ec.name = fs::path(path).stem().string();
    ec.path = path;
    ec.root = unpack(root_raw);
    ec.root_white_turn = (flags & 1) != 0;
    ec.ai_is_white = (flags & 2) != 0;
    ec.root_outcome = (flags >> 2) & 3;

    if (std::memcmp(magic, "MCEXC1\0\0", 8) == 0) {
        for (u64 i = 0; i < n_ai; ++i) {
            u64 k = 0; u16 mv = 0;
            f.read(reinterpret_cast<char*>(&k), 8);
            f.read(reinterpret_cast<char*>(&mv), 2);
            ec.draw_policy[k] = mv;
        }
        return f.good();
    }
    if (std::memcmp(magic, "MCEXC2\0\0", 8) == 0) {
        u64 n_hu = 0;
        f.read(reinterpret_cast<char*>(&n_hu), 8);
        for (u64 i = 0; i < n_ai; ++i) {
            u64 k = 0; u16 mv = 0, d = 0;
            f.read(reinterpret_cast<char*>(&k), 8);
            f.read(reinterpret_cast<char*>(&mv), 2);
            f.read(reinterpret_cast<char*>(&d), 2);
            ec.draw_policy[k] = mv;
            ec.dtd_ai[k] = d;
        }
        for (u64 i = 0; i < n_hu; ++i) {
            u64 k = 0; u16 d = 0;
            f.read(reinterpret_cast<char*>(&k), 8);
            f.read(reinterpret_cast<char*>(&d), 2);
            ec.dtd_hu[k] = d;
        }
        return f.good();
    }
    return false;
}

bool save_claim_v2(const ExactClaim& ec) {
    std::ofstream f(ec.path, std::ios::binary);
    if (!f) return false;
    const char magic[8] = {'M','C','E','X','C','2','\0','\0'};
    u64 root_raw = pack_raw(ec.root);
    u8 flags = (ec.root_white_turn ? 1 : 0) | (ec.ai_is_white ? 2 : 0) | ((ec.root_outcome & 3) << 2);
    u8 pad[7]{};
    u64 n_ai = ec.draw_policy.size();
    u64 n_hu = ec.dtd_hu.size();
    f.write(magic, 8);
    f.write(reinterpret_cast<const char*>(&root_raw), 8);
    f.write(reinterpret_cast<const char*>(&flags), 1);
    f.write(reinterpret_cast<const char*>(pad), 7);
    f.write(reinterpret_cast<const char*>(&n_ai), 8);
    f.write(reinterpret_cast<const char*>(&n_hu), 8);
    for (const auto& kv : ec.draw_policy) {
        u64 k = kv.first;
        u16 mv = kv.second;
        u16 d = ec.dtd_ai.at(k);
        f.write(reinterpret_cast<const char*>(&k), 8);
        f.write(reinterpret_cast<const char*>(&mv), 2);
        f.write(reinterpret_cast<const char*>(&d), 2);
    }
    for (const auto& kv : ec.dtd_hu) {
        u64 k = kv.first;
        u16 d = kv.second;
        f.write(reinterpret_cast<const char*>(&k), 8);
        f.write(reinterpret_cast<const char*>(&d), 2);
    }
    return f.good();
}

int main() {
    Tablebase tb;
    DTDTable dtd;
    if (!tb.load_mmap("tb/microchess_tb6.bin")) { std::fprintf(stderr, "no tb6\n"); return 2; }
    if (!dtd.load_mmap("tb/microchess_dtd6.bin")) { std::fprintf(stderr, "no dtd6\n"); return 2; }

    // 1. Load & tighten exact_ai_wins.bin to exact fixed-point DTM (zero slack, zero violations)
    std::unordered_map<u64, u16> ai_win_move, ai_win_dtm;
    {
        std::ifstream f("exact_proofs/exact_ai_wins.bin", std::ios::binary);
        char magic[8]{}; u64 n = 0;
        f.read(magic, 8); f.read(reinterpret_cast<char*>(&n), 8);
        if (!f || std::memcmp(magic, "MCWIN1\0\0", 8) != 0) return 2;
        ai_win_move.reserve(static_cast<size_t>(n) + 16);
        ai_win_dtm.reserve(static_cast<size_t>(n) + 16);
        for (u64 i = 0; i < n; ++i) {
            u64 k = 0; u16 mv = 0, d = 0;
            f.read(reinterpret_cast<char*>(&k), 8);
            f.read(reinterpret_cast<char*>(&mv), 2);
            f.read(reinterpret_cast<char*>(&d), 2);
            ai_win_move[k] = mv;
            ai_win_dtm[k] = d;
        }
    }

    auto eval_mate_hu = [&](const Pos& w) -> int {
        if (w.castle == 0 && w.men() <= tb.max_men && tb.probe(w) != TB_ILLEGAL) {
            u8 tv = tb.probe(w);
            return tb_is_loss(tv) ? static_cast<int>(tv) : -1;
        }
        Move ms[MAX_MOVES];
        int n = generate_moves(w, ms);
        if (n == 0) return in_check(w, 0) ? 0 : -1;
        int mx = 0;
        for (int i = 0; i < n; ++i) {
            Pos nxt = apply_move(w, ms[i]);
            int d = -1;
            if (nxt.castle == 0 && nxt.men() <= tb.max_men && tb.probe(nxt) != TB_ILLEGAL) {
                u8 tv = tb.probe(nxt);
                if (tb_is_win(tv)) d = static_cast<int>(tv);
            } else {
                auto it = ai_win_dtm.find(pack_canonical(nxt));
                if (it != ai_win_dtm.end()) d = it->second;
            }
            if (d < 0) return -1;
            if (d + 1 > mx) mx = d + 1;
        }
        return mx;
    };

    // Recompute exact fixed-point DTM for the fixed winning policy ai_win_move
    for (int pass = 0; pass < 100; ++pass) {
        size_t chg = 0;
        for (const auto& kv : ai_win_move) {
            Pos u = unpack(kv.first);
            Move m{}; find_move_by_enc(u, kv.second, m);
            int hd = eval_mate_hu(apply_move(u, m));
            if (hd < 0) { std::fprintf(stderr, "FATAL: mate eval failed!\n"); return 3; }
            u16 nd = static_cast<u16>(hd + 1);
            if (ai_win_dtm[kv.first] != nd) { ai_win_dtm[kv.first] = nd; ++chg; }
        }
        if (chg == 0) {
            std::printf("[M<n>] Fixed-point tightened in %d pass(es) (exact equality on all %zu AI_WIN states!)\n",
                pass, ai_win_move.size());
            break;
        }
    }

    // Re-save tightened exact_ai_wins.bin
    {
        std::ofstream f("exact_proofs/exact_ai_wins.bin", std::ios::binary);
        const char magic[8] = {'M','C','W','I','N','1','\0','\0'};
        u64 n = ai_win_move.size();
        f.write(magic, 8); f.write(reinterpret_cast<const char*>(&n), 8);
        for (const auto& kv : ai_win_move) {
            u64 k = kv.first; u16 mv = kv.second; u16 d = ai_win_dtm[k];
            f.write(reinterpret_cast<const char*>(&k), 8);
            f.write(reinterpret_cast<const char*>(&mv), 2);
            f.write(reinterpret_cast<const char*>(&d), 2);
        }
    }

    // Verify ZERO mate violations & ZERO slack
    for (const auto& kv : ai_win_move) {
        Pos u = unpack(kv.first);
        Move m{}; find_move_by_enc(u, kv.second, m);
        int hd = eval_mate_hu(apply_move(u, m));
        if (hd + 1 != ai_win_dtm[kv.first]) {
            std::fprintf(stderr, "FATAL: M<n> equality failed at %s!\n", board_str(u).c_str());
            return 4;
        }
    }

    // 2. Load, bake exact minimax DTD, verify, and save all 12 exact_claim*.bin as MCEXC2!
    std::vector<std::string> files;
    for (const auto& e : fs::directory_iterator("exact_proofs")) {
        std::string fn = e.path().filename().string();
        if (fn.rfind("exact_claim", 0) == 0 && e.path().extension() == ".bin") files.push_back(e.path().string());
    }
    std::sort(files.begin(), files.end());

    std::vector<ExactClaim> claims;
    for (const auto& path : files) {
        ExactClaim ec;
        if (!load_claim_any(path, ec)) { std::fprintf(stderr, "Failed loading %s\n", path.c_str()); return 5; }
        ec.dtd_ai.clear();
        ec.dtd_hu.clear();

        if (ec.root_outcome == 1) {
            std::vector<u64> ai_nodes, hu_nodes;
            std::unordered_set<u64> hu_set;
            for (const auto& kv : ec.draw_policy) {
                ai_nodes.push_back(kv.first);
                ec.dtd_ai[kv.first] = DIST_INF16;
                Pos u = unpack(kv.first);
                Move m{}; find_move_by_enc(u, kv.second, m);
                Pos w = apply_move(u, m);
                if (!(w.castle == 0 && w.men() <= tb.max_men && tb.probe(w) != TB_ILLEGAL)) {
                    u64 wk = pack_raw(w);
                    if (hu_set.insert(wk).second) {
                        hu_nodes.push_back(wk);
                        ec.dtd_hu[wk] = DIST_INF16;
                    }
                }
            }

            auto get_ai = [&](const Pos& u) -> int {
                Move ms[MAX_MOVES];
                if (generate_moves(u, ms) == 0 || both_insufficient(u)) return 0;
                if (u.castle == 0 && u.men() <= tb.max_men) {
                    u8 da, dh;
                    if (dtd.probe(tb, u, da, dh)) return (da == DTD_INF) ? DIST_INF : static_cast<int>(da);
                }
                auto it = ec.dtd_ai.find(pack_raw(u));
                return (it != ec.dtd_ai.end() && it->second != DIST_INF16) ? static_cast<int>(it->second) : DIST_INF;
            };
            auto get_hu = [&](const Pos& w) -> int {
                Move ms[MAX_MOVES];
                if (generate_moves(w, ms) == 0 || both_insufficient(w)) return 0;
                if (w.castle == 0 && w.men() <= tb.max_men) {
                    u8 da, dh;
                    if (dtd.probe(tb, w, da, dh)) return (dh == DTD_INF) ? DIST_INF : static_cast<int>(dh);
                }
                auto it = ec.dtd_hu.find(pack_raw(w));
                return (it != ec.dtd_hu.end() && it->second != DIST_INF16) ? static_cast<int>(it->second) : DIST_INF;
            };

            for (int iter = 0; iter < 500; ++iter) {
                int chg = 0;
                for (u64 wk : hu_nodes) {
                    Pos w = unpack(wk);
                    Move hms[MAX_MOVES];
                    int hn = generate_moves(w, hms);
                    if (hn == 0 || both_insufficient(w)) {
                        if (ec.dtd_hu[wk] != 0) { ec.dtd_hu[wk] = 0; ++chg; }
                        continue;
                    }
                    int mx = 0;
                    bool any_inf = false;
                    for (int i = 0; i < hn; ++i) {
                        Pos nxt = apply_move(w, hms[i]);
                        if (nxt.castle == 0 && nxt.men() <= tb.max_men && tb.probe(nxt) != TB_ILLEGAL) {
                            if (tb.probe(nxt) != TB_DRAW) continue;
                        } else if (ai_win_move.count(pack_canonical(nxt))) {
                            continue;
                        }
                        int d = get_ai(nxt);
                        if (d >= DIST_INF) { any_inf = true; break; }
                        if (d + 1 > mx) mx = d + 1;
                    }
                    u16 nv = any_inf ? DIST_INF16 : static_cast<u16>(mx);
                    if (nv < ec.dtd_hu[wk]) { ec.dtd_hu[wk] = nv; ++chg; }
                }
                for (u64 uk : ai_nodes) {
                    Pos u = unpack(uk);
                    Move m{}; find_move_by_enc(u, ec.draw_policy[uk], m);
                    int wd = get_hu(apply_move(u, m));
                    u16 nv = (wd >= DIST_INF) ? DIST_INF16 : static_cast<u16>(wd + 1);
                    if (nv < ec.dtd_ai[uk]) { ec.dtd_ai[uk] = nv; ++chg; }
                }
                if (chg == 0) break;
            }

            // Exhaustive edge check on this claim!
            for (u64 uk : ai_nodes) {
                int ud = get_ai(unpack(uk));
                Pos u = unpack(uk);
                Move m{}; find_move_by_enc(u, ec.draw_policy[uk], m);
                int wd = get_hu(apply_move(u, m));
                if (ud < DIST_INF && wd != ud - 1) { std::fprintf(stderr, "FATAL AI DTD mismatch!\n"); return 6; }
                if (ud >= DIST_INF && wd < DIST_INF) { std::fprintf(stderr, "FATAL AI INF mismatch!\n"); return 6; }
            }
            for (u64 wk : hu_nodes) {
                int wd = get_hu(unpack(wk));
                Pos w = unpack(wk);
                Move hms[MAX_MOVES];
                int hn = generate_moves(w, hms);
                for (int i = 0; i < hn; ++i) {
                    Pos nxt = apply_move(w, hms[i]);
                    if (nxt.castle == 0 && nxt.men() <= tb.max_men && tb.probe(nxt) != TB_ILLEGAL) {
                        if (tb.probe(nxt) != TB_DRAW) continue;
                    } else if (ai_win_move.count(pack_canonical(nxt))) {
                        continue;
                    }
                    int nd = get_ai(nxt);
                    if (wd < DIST_INF && !(nd <= wd - 1)) {
                        std::fprintf(stderr, "FATAL HUMAN DTD MONOTONICITY VIOLATION: %d -> %d!\n", wd, nd);
                        return 7;
                    }
                }
            }
        }

        if (!save_claim_v2(ec)) { std::fprintf(stderr, "Failed saving %s\n", ec.path.c_str()); return 8; }
        std::printf("  Baked MCEXC2 %-26s (ai=%4zu, hu=%4zu)\n",
            ec.name.c_str(), ec.draw_policy.size(), ec.dtd_hu.size());
        claims.push_back(std::move(ec));
    }

    // 3. Simulate 10,000 random games across ALL 12 claims (including TB6 endgames!)
    //    verifying strict non-increase on EVERY SINGLE PLY for BOTH D<n> and M<n>!
    std::mt19937_64 rng(20261202ULL);
    u64 total_plies = 0, finite_d_steps = 0, mate_steps = 0;
    for (const auto& ec : claims) {
        auto get_val = [&](const Pos& p, bool is_ai_turn, bool& is_mate) -> int {
            Move ms[MAX_MOVES];
            int n = generate_moves(p, ms);
            if (n == 0) {
                is_mate = in_check(p, 0);
                return 0;
            }
            if (both_insufficient(p)) { is_mate = false; return 0; }
            if (p.castle == 0 && p.men() <= tb.max_men && tb.probe(p) != TB_ILLEGAL) {
                u8 tv = tb.probe(p);
                if (tv == TB_DRAW) {
                    is_mate = false;
                    u8 da, dh;
                    dtd.probe(tb, p, da, dh);
                    u8 v = is_ai_turn ? da : dh;
                    return (v == DTD_INF) ? DIST_INF : static_cast<int>(v);
                }
                is_mate = true;
                return static_cast<int>(tv);
            }
            if (is_ai_turn) {
                auto wit = ai_win_dtm.find(pack_canonical(p));
                if (wit != ai_win_dtm.end()) { is_mate = true; return wit->second; }
                is_mate = false;
                auto dit = ec.dtd_ai.find(pack_raw(p));
                return (dit != ec.dtd_ai.end() && dit->second != DIST_INF16) ? dit->second : DIST_INF;
            } else {
                auto dit = ec.dtd_hu.find(pack_raw(p));
                if (dit != ec.dtd_hu.end()) {
                    is_mate = false;
                    return (dit->second == DIST_INF16) ? DIST_INF : dit->second;
                }
                // Must be in AI_WIN region
                is_mate = true;
                return eval_mate_hu(p);
            }
        };

        auto pick_ai_move = [&](const Pos& u) -> Move {
            Move ms[MAX_MOVES];
            int n = generate_moves(u, ms);
            if (u.castle == 0 && u.men() <= tb.max_men && tb.probe(u) != TB_ILLEGAL) {
                u8 tv = tb.probe(u);
                if (tb_is_win(tv)) {
                    int bi = 0, bcv = 9999;
                    for (int i = 0; i < n; ++i) {
                        u8 cv = tb.probe(apply_move(u, ms[i]));
                        if (tb_is_loss(cv) && cv < bcv) { bcv = cv; bi = i; }
                    }
                    return ms[bi];
                }
                // TB_DRAW: MUST minimize dtd_hu so finite D<n> strictly drops by 1!
                int bi = -1, best_d = DIST_INF + 1;
                for (int i = 0; i < n; ++i) {
                    Pos nxt = apply_move(u, ms[i]);
                    if (tb.probe(nxt) != TB_DRAW) continue;
                    u8 da, dh;
                    dtd.probe(tb, nxt, da, dh);
                    int dv = (dh == DTD_INF) ? DIST_INF : static_cast<int>(dh);
                    if (dv < best_d) { best_d = dv; bi = i; }
                }
                return ms[bi];
            }
            bool mir = false;
            u64 ck = pack_canonical(u, &mir);
            auto wit = ai_win_move.find(ck);
            if (wit != ai_win_move.end()) {
                Move m{};
                find_move_by_enc(u, mir ? mirror_move_enc(wit->second) : wit->second, m);
                return m;
            }
            Move m{};
            find_move_by_enc(u, ec.draw_policy.at(pack_raw(u)), m);
            return m;
        };

        for (int g = 0; g < 1000; ++g) {
            Pos cur = ec.root;
            bool ai_turn = true;
            bool prev_mate = false;
            int prev_val = get_val(cur, ai_turn, prev_mate);
            for (int ply = 0; ply < 160; ++ply) {
                Move ms[MAX_MOVES];
                int n = generate_moves(cur, ms);
                if (n == 0 || both_insufficient(cur)) break;

                Move chosen{};
                if (ai_turn) {
                    chosen = pick_ai_move(cur);
                } else {
                    // Mix of staying in draw (70%) and random legal moves (30%) to stress both D<n> and M<n>!
                    std::vector<int> draw_i;
                    for (int i = 0; i < n; ++i) {
                        bool cm = false;
                        get_val(apply_move(cur, ms[i]), true, cm);
                        if (!cm) draw_i.push_back(i);
                    }
                    if (!draw_i.empty() && (rng() % 10) < 7) {
                        chosen = ms[draw_i[rng() % draw_i.size()]];
                    } else {
                        chosen = ms[rng() % n];
                    }
                }
                cur = apply_move(cur, chosen);
                ai_turn = !ai_turn;
                bool cur_mate = false;
                int cur_val = get_val(cur, ai_turn, cur_mate);
                ++total_plies;

                if (prev_mate) {
                    if (!cur_mate || cur_val >= prev_val) {
                        std::fprintf(stderr, "SIM FAIL [MATE]: %d -> %d (mate=%d)!\n", prev_val, cur_val, (int)cur_mate);
                        return 9;
                    }
                    ++mate_steps;
                } else if (!cur_mate) {
                    // Stayed in DRAW! Check strict decrease whenever prev_val < DIST_INF!
                    if (prev_val < DIST_INF) {
                        if (cur_val >= prev_val) {
                            std::fprintf(stderr, "SIM FAIL [DRAW MONOTONICITY]: D%d -> D%d at %s!\n",
                                prev_val, cur_val, board_str(cur).c_str());
                            return 10;
                        }
                        ++finite_d_steps;
                    }
                }
                // Note: prev_mate==false && cur_mate==true is Human blundering from DRAW into AI_WIN (allowed!).
                prev_mate = cur_mate;
                prev_val = cur_val;
            }
        }
    }

    std::printf("\n100%% SIMULATION MONOTONICITY AUDIT PASSED across 12,000 games (%llu plies | %llu finite D<n> steps | %llu M<n> steps) — ZERO violations!\n",
        (unsigned long long)total_plies, (unsigned long long)finite_d_steps, (unsigned long long)mate_steps);
    return 0;
}
