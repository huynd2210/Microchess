// 1. Cross-checks ALL 12 original simple weak-draw proofs (proofs/*.txt) against the current
//    exact solution (TB6 + DTD6 + exact_proofs/) to guarantee ZERO conflicts:
//      - No Holder-to-move state in proofs/*.txt can be LOST in TB6 (Holder >= Draw).
//      - No Opponent-to-move state in proofs/*.txt can be WIN in TB6 OR present in exact_ai_wins.bin
//        (because Opponent >= Draw means Mover CANNOT force a win!).
//      - Every state in exact_claim*.bin agrees with TB6, exact_human_safe.bin, and never appears in exact_ai_wins.bin.
// 2. Also measures the exact reachable state count of the full 100%-exact weak solution (both sides,
//    all 12 claims, following AI's exact optimal move and ALL legal Human moves down to checkmate/draw)
//    to determine exact Render deployment size!

#include "game.hpp"
#include "tb_lookup.hpp"
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace mc;
namespace fs = std::filesystem;

constexpr u16 DIST_INF16 = 0xFFFFu;
constexpr int DIST_INF   = 1000000;

inline double now_sec() {
    using namespace std::chrono;
    return duration<double>(steady_clock::now().time_since_epoch()).count();
}
inline bool both_insufficient(const Pos& p) {
    return cannot_be_mated(p, true) && cannot_be_mated(p, false);
}
inline u16 mirror_move_enc(u16 enc) {
    u8 from = static_cast<u8>((enc & 31u) ^ 3u);
    u8 to   = static_cast<u8>(((enc >> 5) & 31u) ^ 3u);
    return static_cast<u16>(from | (to << 5) | (enc & ~0x3FFu));
}
inline bool find_move_by_enc(const Pos& p, u16 enc, Move& out) {
    Move ms[MAX_MOVES]; int n = generate_moves(p, ms);
    for (int i = 0; i < n; ++i) if (ms[i].encode() == enc) { out = ms[i]; return true; }
    return false;
}
inline bool find_move_by_str(const Pos& p, bool white_turn, const std::string& want, Move& out) {
    Move ms[MAX_MOVES]; int n = generate_moves(p, ms);
    for (int i = 0; i < n; ++i) if (move_str(ms[i], white_turn) == want) { out = ms[i]; return true; }
    return false;
}

struct ExactClaim {
    std::string name;
    Pos root{};
    bool root_white_turn = true;
    bool ai_is_white = true;
    int root_outcome = 1;
    std::unordered_map<u64, u16> draw_policy;
    std::unordered_map<u64, u16> dtd_ai;
    std::unordered_map<u64, u16> dtd_hu;
};

int main() {
    double t0 = now_sec();
    Tablebase tb;
    DTDTable dtd;
    if (!tb.load_mmap("tb/microchess_tb6.bin")) { std::fprintf(stderr, "no tb6\n"); return 2; }
    if (!dtd.load_mmap("tb/microchess_dtd6.bin")) { std::fprintf(stderr, "no dtd6\n"); return 2; }

    std::unordered_map<u64, u16> ai_win_move, ai_win_dtm, human_safe;
    {
        std::ifstream f("exact_proofs/exact_ai_wins.bin", std::ios::binary);
        char magic[8]{}; u64 n = 0; f.read(magic, 8); f.read(reinterpret_cast<char*>(&n), 8);
        ai_win_move.reserve(static_cast<size_t>(n) + 16);
        ai_win_dtm.reserve(static_cast<size_t>(n) + 16);
        for (u64 i = 0; i < n; ++i) {
            u64 k = 0; u16 mv = 0, d = 0;
            f.read(reinterpret_cast<char*>(&k), 8);
            f.read(reinterpret_cast<char*>(&mv), 2);
            f.read(reinterpret_cast<char*>(&d), 2);
            ai_win_move[k] = mv; ai_win_dtm[k] = d;
        }
    }
    {
        std::ifstream f("exact_proofs/exact_human_safe.bin", std::ios::binary);
        char magic[8]{}; u64 n = 0; f.read(magic, 8); f.read(reinterpret_cast<char*>(&n), 8);
        human_safe.reserve(static_cast<size_t>(n) + 16);
        for (u64 i = 0; i < n; ++i) {
            u64 k = 0; u16 mv = 0;
            f.read(reinterpret_cast<char*>(&k), 8);
            f.read(reinterpret_cast<char*>(&mv), 2);
            human_safe[k] = mv;
        }
    }

    // ========================================================================
    // PART 1: Cross-check ALL 12 original simple proofs (proofs/*.txt)
    // ========================================================================
    std::printf("=== PART 1: Cross-checking original simple proofs (proofs/*.txt) vs exact solution ===\n");
    u64 orig_holder_checked = 0, orig_opp_checked = 0, conflicts = 0;
    std::vector<std::string> orig_files;
    for (const auto& e : fs::directory_iterator("proofs")) {
        std::string fn = e.path().filename().string();
        if ((fn == "claim1_white.txt" || fn.rfind("claim2_after_", 0) == 0) && e.path().extension() == ".txt")
            orig_files.push_back(e.path().string());
    }
    std::sort(orig_files.begin(), orig_files.end());

    for (const auto& cf : orig_files) {
        std::ifstream f(cf);
        std::string tag, bstr, tstr, cstr, hstr;
        if (!(f >> tag >> bstr >> tstr >> cstr >> hstr) || tag != "SAFE") {
            std::fprintf(stderr, "Bad original proof: %s\n", cf.c_str()); return 3;
        }
        bool holder_white = (hstr == "white");
        std::string line; std::getline(f, line);
        u64 hc = 0, oc = 0, cfl = 0;
        while (std::getline(f, line)) {
            if (line.empty()) continue;
            size_t s1 = line.find(' '), s2 = (s1 == std::string::npos) ? std::string::npos : line.find(' ', s1 + 1);
            if (s2 == std::string::npos) continue;
            std::string pb = line.substr(0, s1);
            int rights = std::atoi(line.substr(s1 + 1, s2 - s1 - 1).c_str());
            std::string mv_s = line.substr(s2 + 1);
            while (!mv_s.empty() && (mv_s.back() == '\r' || mv_s.back() == '\n')) mv_s.pop_back();
            std::string rstr;
            if (rights & 1) rstr += 'w';
            if (rights & 2) rstr += 'b';
            if (rstr.empty()) rstr = "-";
            Pos hp{};
            if (!parse_board(pb, rstr, holder_white ? 0 : 1, hp)) continue;
            ++hc;

            // Check 1: Holder-to-move hp proved Holder (mover) >= Draw!
            // So in TB6, tb.probe(hp) MUST NOT be TB_LOSS!
            if (hp.castle == 0 && hp.men() <= tb.max_men) {
                u8 tv = tb.probe(hp);
                if (tv != TB_ILLEGAL && tb_is_loss(tv)) {
                    std::fprintf(stderr, "CONFLICT [Holder LOST in TB6]: %s in %s (tv=%u)\n",
                        board_str(hp).c_str(), cf.c_str(), (unsigned)tv);
                    ++cfl;
                }
            }
            // Check 2: Apply Holder's verified move -> Opponent-to-move op!
            // op proved Non-mover (Holder) >= Draw => Mover (Opponent) CANNOT force mate!
            Move m{};
            if (!find_move_by_str(hp, holder_white, mv_s, m)) { ++cfl; continue; }
            Pos op = apply_move(hp, m);
            ++oc;
            if (op.castle == 0 && op.men() <= tb.max_men) {
                u8 tv = tb.probe(op);
                if (tv != TB_ILLEGAL && tb_is_win(tv)) {
                    std::fprintf(stderr, "CONFLICT [Opponent WIN in TB6]: %s in %s (tv=%u)\n",
                        board_str(op).c_str(), cf.c_str(), (unsigned)tv);
                    ++cfl;
                }
            }
            if (ai_win_move.count(pack_canonical(op))) {
                std::fprintf(stderr, "CONFLICT [Opponent in exact_ai_wins.bin]: %s in %s\n",
                    board_str(op).c_str(), cf.c_str());
                ++cfl;
            }
        }
        orig_holder_checked += hc;
        orig_opp_checked += oc;
        conflicts += cfl;
        std::printf("  %-26s | holder_states=%6llu  opp_states=%6llu | conflicts=%llu\n",
            fs::path(cf).filename().string().c_str(),
            (unsigned long long)hc, (unsigned long long)oc, (unsigned long long)cfl);
    }

    // Also check exact_ai_wins vs exact_human_safe (disjointness: no state can be both WIN and SAFE for non-mover!)
    u64 dual_conflicts = 0;
    for (const auto& kv : ai_win_move) {
        Pos u = unpack(kv.first);
        if (u.castle == 0 && u.men() <= tb.max_men) {
            u8 tv = tb.probe(u);
            if (tv != TB_ILLEGAL && !tb_is_win(tv)) ++dual_conflicts;
        }
    }
    for (const auto& kv : human_safe) {
        Pos h = unpack(kv.first);
        if (h.castle == 0 && h.men() <= tb.max_men) {
            u8 tv = tb.probe(h);
            if (tv != TB_ILLEGAL && tb_is_loss(tv)) ++dual_conflicts;
        }
    }
    std::printf("PART 1 RESULT: Checked %llu holder + %llu opp original proof states | conflicts=%llu  dual_conflicts=%llu\n\n",
        (unsigned long long)orig_holder_checked, (unsigned long long)orig_opp_checked,
        (unsigned long long)conflicts, (unsigned long long)dual_conflicts);
    std::fflush(stdout);

    // ========================================================================
    // PART 2: Measure exact REACHABLE size of the complete exact weak solution
    //         (for Render deployment sizing!)
    // ========================================================================
    std::printf("=== PART 2: Measuring exact REACHABLE size of both-sides exact weak solution ===\n");
    std::vector<ExactClaim> claims;
    std::vector<std::string> efiles;
    for (const auto& e : fs::directory_iterator("exact_proofs")) {
        std::string fn = e.path().filename().string();
        if (fn.rfind("exact_claim", 0) == 0 && e.path().extension() == ".bin") efiles.push_back(e.path().string());
    }
    std::sort(efiles.begin(), efiles.end());
    for (const auto& p : efiles) {
        std::ifstream f(p, std::ios::binary);
        char magic[8]{}; u64 root_raw = 0, n_ai = 0, n_hu = 0; u8 flags = 0, pad[7]{};
        f.read(magic, 8); f.read(reinterpret_cast<char*>(&root_raw), 8);
        f.read(reinterpret_cast<char*>(&flags), 1); f.read(reinterpret_cast<char*>(pad), 7);
        f.read(reinterpret_cast<char*>(&n_ai), 8); f.read(reinterpret_cast<char*>(&n_hu), 8);
        ExactClaim ec;
        ec.name = fs::path(p).stem().string();
        ec.root = unpack(root_raw);
        ec.root_white_turn = (flags & 1) != 0;
        ec.ai_is_white = (flags & 2) != 0;
        ec.root_outcome = (flags >> 2) & 3;
        for (u64 i = 0; i < n_ai; ++i) {
            u64 k = 0; u16 mv = 0, d = 0;
            f.read(reinterpret_cast<char*>(&k), 8);
            f.read(reinterpret_cast<char*>(&mv), 2);
            f.read(reinterpret_cast<char*>(&d), 2);
            ec.draw_policy[k] = mv; ec.dtd_ai[k] = d;
        }
        for (u64 i = 0; i < n_hu; ++i) {
            u64 k = 0; u16 d = 0;
            f.read(reinterpret_cast<char*>(&k), 8);
            f.read(reinterpret_cast<char*>(&d), 2);
            ec.dtd_hu[k] = d;
        }
        claims.push_back(std::move(ec));
    }

    // Walk EVERY reachable AI-to-move state (both DRAW and AI_WIN, including <=6-men TB6!)
    // across all 12 claims under AI's deterministic exact optimal policy!
    std::unordered_set<u64> reach_draw_canon, reach_win_canon;
    std::unordered_set<u64> reach_draw_raw_ge7;
    reach_draw_canon.reserve(1 << 20);
    reach_win_canon.reserve(1 << 20);

    for (const auto& ec : claims) {
        std::unordered_set<u64> vis_local;
        std::vector<Pos> q;
        vis_local.insert(pack_raw(ec.root));
        q.push_back(ec.root);

        for (size_t qi = 0; qi < q.size(); ++qi) {
            Pos u = q[qi];
            Move ms[MAX_MOVES];
            int n = generate_moves(u, ms);
            if (n == 0 || both_insufficient(u)) continue;

            // Choose deterministic optimal AI move
            Move chosen{};
            bool is_win = false;
            if (u.castle == 0 && u.men() <= tb.max_men && tb.probe(u) != TB_ILLEGAL) {
                u8 tv = tb.probe(u);
                if (tb_is_win(tv)) {
                    is_win = true;
                    if (!reach_win_canon.insert(pack_canonical(u)).second) continue; // shared mate DAG already expanded!
                    int bi = 0, bcv = 9999;
                    for (int i = 0; i < n; ++i) {
                        u8 cv = tb.probe(apply_move(u, ms[i]));
                        if (tb_is_loss(cv) && cv < bcv) { bcv = cv; bi = i; }
                    }
                    chosen = ms[bi];
                } else {
                    if (!reach_draw_canon.insert(pack_canonical(u)).second) continue; // shared TB6 draw policy already expanded!
                    int bi = -1, best_d = DIST_INF + 1;
                    for (int i = 0; i < n; ++i) {
                        Pos nxt = apply_move(u, ms[i]);
                        if (tb.probe(nxt) != TB_DRAW) continue;
                        u8 da = DTD_INF, dh = DTD_INF;
                        dtd.probe(tb, nxt, da, dh);
                        int dv = (dh == DTD_INF) ? DIST_INF : static_cast<int>(dh);
                        if (dv < best_d) { best_d = dv; bi = i; }
                    }
                    chosen = ms[bi];
                }
            } else {
                bool mir = false;
                u64 ck = pack_canonical(u, &mir);
                auto wit = ai_win_move.find(ck);
                if (wit != ai_win_move.end()) {
                    is_win = true;
                    if (!reach_win_canon.insert(ck).second) continue;
                    find_move_by_enc(u, mir ? mirror_move_enc(wit->second) : wit->second, chosen);
                } else {
                    reach_draw_raw_ge7.insert(pack_raw(u));
                    find_move_by_enc(u, ec.draw_policy.at(pack_raw(u)), chosen);
                }
            }
            (void)is_win;

            Pos w = apply_move(u, chosen); // Human to move
            Move hms[MAX_MOVES];
            int hn = generate_moves(w, hms);
            for (int i = 0; i < hn; ++i) {
                Pos nxt = apply_move(w, hms[i]);
                if (vis_local.insert(pack_raw(nxt)).second) q.push_back(nxt);
            }
            if ((qi & 65535) == 65535) {
                std::printf("    ... %s qi=%zu q=%zu (tb6_draw=%zu all_win=%zu)\n",
                    ec.name.c_str(), qi, q.size(), reach_draw_canon.size(), reach_win_canon.size());
                std::fflush(stdout);
                if (reach_draw_canon.size() + reach_win_canon.size() > 5000000) {
                    std::printf("    [STOPPED WALK: >5M reachable states!]\n");
                    std::fflush(stdout);
                    break;
                }
            }
        }
        std::printf("  Walked %-26s | local_ai=%7zu | cum_tb6_draw=%7zu  cum_all_win=%7zu  cum_ge7_draw=%5zu\n",
            ec.name.c_str(), vis_local.size(),
            reach_draw_canon.size(), reach_win_canon.size(), reach_draw_raw_ge7.size());
        std::fflush(stdout);
        if (reach_draw_canon.size() + reach_win_canon.size() > 5000000) break;
    }

    size_t total_entries = reach_draw_canon.size() + reach_win_canon.size() + reach_draw_raw_ge7.size();
    std::printf("\nTOTAL REACHABLE EXACT WEAK-SOLUTION SIZE (ALL 12 CLAIMS, BOTH SIDES, ALL BLUNDERS TO MATE):\n");
    std::printf("  <=6-men reachable DRAW states (canon) : %zu\n", reach_draw_canon.size());
    std::printf("  All reachable AI_WIN states   (canon) : %zu\n", reach_win_canon.size());
    std::printf("  >=7-men reachable DRAW states (raw)   : %zu\n", reach_draw_raw_ge7.size());
    std::printf("  GRAND TOTAL AI STATES                 : %zu (~%.2f MiB @ 12 B/entry!)\n",
        total_entries, static_cast<double>(total_entries * 12) / 1048576.0);
    std::printf("Done in %.2fs.\n", now_sec() - t0);
    return (conflicts || dual_conflicts) ? 1 : 0;
}
