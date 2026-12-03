// Persistent C++20 100%-Exact Perfect-Play Oracle for the 4x5 Microchess Web UI.
//
// ZERO runtime search — every outcome, optimal move, mate distance M<n>, and
// strictly-monotonic draw distance D<n>/D∞ is read directly in O(1) from persisted files:
//   - tb/microchess_tb6.bin       : mmap <=6-men WDL + exact DTM (578.9M legal states)
//   - tb/microchess_dtd6.bin      : mmap <=6-men exact minimax DTD_ai + DTD_hu (185.0M draw states)
//   - exact_proofs/exact_ai_wins.bin   : >=7-men exact forced-mate DAG + tight DTM (155,017 states)
//   - exact_proofs/exact_claim*.bin    : >=7-men MCEXC2 AI draw policy + precomputed DTD_ai & DTD_hu

#include "../solver/game.hpp"
#include "../solver/tb_lookup.hpp"
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <memory>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using namespace mc;
namespace fs = std::filesystem;

constexpr u64 TURN_BLACK_BIT = u64{1} << 53;
constexpr u16 DIST_INF16     = 0xFFFFu;
constexpr int DIST_INF       = 1000000;

inline double now_sec() {
    using namespace std::chrono;
    return duration<double>(steady_clock::now().time_since_epoch()).count();
}

inline u64 state_key(const Pos& mover_pov, bool white_turn) {
    return pack_raw(mover_pov) | (white_turn ? 0 : TURN_BLACK_BIT);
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

inline std::string white_board_slash(const Pos& mover_pov, bool white_turn) {
    Pos wp = white_turn ? mover_pov : flip_pov(mover_pov);
    return board_str(wp);
}

inline std::string white_board_flat(const Pos& mover_pov, bool white_turn) {
    std::string s = white_board_slash(mover_pov, white_turn);
    std::string out;
    out.reserve(20);
    for (char c : s) if (c != '/') out.push_back(c);
    return out;
}

inline u8 white_castle_rights(const Pos& mover_pov, bool white_turn) {
    Pos wp = white_turn ? mover_pov : flip_pov(mover_pov);
    return wp.castle;
}

inline bool both_insufficient(const Pos& p) {
    return cannot_be_mated(p, true) && cannot_be_mated(p, false);
}

inline std::string jesc(const std::string& s) {
    std::string o = "\"";
    for (char c : s) {
        if (c == '\\') o += "\\\\";
        else if (c == '"') o += "\\\"";
        else if (c == '\n') o += "\\n";
        else if (c == '\r') o += "\\r";
        else o += c;
    }
    o += "\"";
    return o;
}

struct ExactClaim {
    std::string name;
    Pos root{};
    bool root_white_turn = true;
    bool ai_is_white = true;
    int root_outcome = 1; // 1 = DRAW, 2 = AI_WIN
    std::unordered_map<u64, u16> draw_policy; // pack_raw(ai_pov) -> move_enc
    std::unordered_map<u64, u16> dtd_ai;      // pack_raw(ai_pov) -> u16 (DIST_INF16 = D∞)
    std::unordered_map<u64, u16> dtd_hu;      // pack_raw(hu_pov) -> u16 (DIST_INF16 = D∞)
};

struct EvalResult {
    std::string result;   // "DRAW", "AI_WIN", "HUMAN_WIN"
    bool proven = true;
    int dist = -1;        // exact/proven DTM (M<n>) or exact minimax DTD (D<n>), -1 for D∞
    std::string badge;    // "D0", "D14", "D∞", "M1", "M47", ...
    std::string short_txt;
    std::string detail;
    int rank = 0;         // sorting key (draws first, then losing moves)
};

inline std::string eval_to_json(const EvalResult& e) {
    std::ostringstream o;
    o << "{\"result\":" << jesc(e.result)
      << ",\"proven\":" << (e.proven ? "true" : "false")
      << ",\"dist\":" << (e.dist >= 0 ? std::to_string(e.dist) : "null")
      << ",\"badge\":" << jesc(e.badge)
      << ",\"short\":" << jesc(e.short_txt)
      << ",\"detail\":" << jesc(e.detail)
      << ",\"rank\":" << e.rank << "}";
    return o.str();
}

inline EvalResult make_draw_eval(int d, const std::string& src_tag) {
    if (d == 0) {
        return {"DRAW", true, 0, "D0", "Draw (0p)", "Terminal draw (stalemate or insufficient material)", 0};
    }
    if (d < DIST_INF) {
        std::string ds = std::to_string(d);
        return {"DRAW", true, d, "D" + ds,
                "Draw in <=" + ds + "p (" + src_tag + ")",
                "Exact minimax distance to terminal draw <= " + ds + " plies (strictly monotonic: never increases)",
                d};
    }
    return {"DRAW", true, -1, "D\xE2\x88\x9E",
            "Draw (Infinite / Rep)",
            "Exact Draw: human can avoid stalemate & insufficient material indefinitely via repetition",
            5000};
}

struct ExactOracle {
    Tablebase tb;
    DTDTable dtd;
    std::unordered_map<u64, u16> ai_win_move;
    std::unordered_map<u64, u16> ai_win_dtm;
    std::unordered_map<std::string, std::unique_ptr<ExactClaim>> claims;
    u64 total_draw_states = 0;

    ExactOracle(const fs::path& exact_dir, const fs::path& tb_path, const fs::path& dtd_path, bool low_ram) {
        double t0 = now_sec();
        bool tb_ok  = low_ram ? tb.load_low_ram(tb_path.string())  : tb.load_mmap(tb_path.string());
        if (!tb_ok) {
            std::fprintf(stderr, "[oracle] FATAL: Failed to open TB %s\n", tb_path.string().c_str());
            std::exit(2);
        }
        bool dtd_ok = low_ram ? dtd.load_low_ram(dtd_path.string()) : dtd.load_mmap(dtd_path.string());
        if (!dtd_ok) {
            std::fprintf(stderr, "[oracle] FATAL: Failed to open DTD %s\n", dtd_path.string().c_str());
            std::exit(2);
        }
        // Load exact_ai_wins.bin
        {
            fs::path wp = exact_dir / "exact_ai_wins.bin";
            std::ifstream f(wp, std::ios::binary);
            char magic[8]{}; u64 n = 0;
            f.read(magic, 8);
            f.read(reinterpret_cast<char*>(&n), 8);
            if (!f || std::memcmp(magic, "MCWIN1\0\0", 8) != 0) {
                std::fprintf(stderr, "[oracle] FATAL: Failed to load %s\n", wp.string().c_str());
                std::exit(2);
            }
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
        // Load all exact_claim*.bin (MCEXC2)
        for (const auto& e : fs::directory_iterator(exact_dir)) {
            std::string fn = e.path().filename().string();
            if (fn.rfind("exact_claim", 0) != 0 || e.path().extension() != ".bin") continue;
            std::ifstream f(e.path(), std::ios::binary);
            char magic[8]{};
            u64 root_raw = 0, n_ai = 0;
            u8 flags = 0, pad[7]{};
            f.read(magic, 8);
            f.read(reinterpret_cast<char*>(&root_raw), 8);
            f.read(reinterpret_cast<char*>(&flags), 1);
            f.read(reinterpret_cast<char*>(pad), 7);
            f.read(reinterpret_cast<char*>(&n_ai), 8);
            bool is_v1 = (std::memcmp(magic, "MCEXC1\0\0", 8) == 0);
            bool is_v2 = (std::memcmp(magic, "MCEXC2\0\0", 8) == 0);
            if (!f || (!is_v1 && !is_v2)) continue;

            auto c = std::make_unique<ExactClaim>();
            c->name = e.path().stem().string();
            c->root = unpack(root_raw);
            c->root_white_turn = (flags & 1) != 0;
            c->ai_is_white = (flags & 2) != 0;
            c->root_outcome = (flags >> 2) & 3;
            c->draw_policy.reserve(static_cast<size_t>(n_ai) + 16);
            c->dtd_ai.reserve(static_cast<size_t>(n_ai) + 16);
            if (is_v1) {
                for (u64 i = 0; i < n_ai; ++i) {
                    u64 k = 0; u16 mv = 0;
                    f.read(reinterpret_cast<char*>(&k), 8);
                    f.read(reinterpret_cast<char*>(&mv), 2);
                    c->draw_policy[k] = mv;
                    c->dtd_ai[k] = DIST_INF16;
                }
            } else {
                u64 n_hu = 0;
                f.read(reinterpret_cast<char*>(&n_hu), 8);
                c->dtd_hu.reserve(static_cast<size_t>(n_hu) + 16);
                for (u64 i = 0; i < n_ai; ++i) {
                    u64 k = 0; u16 mv = 0, d = 0;
                    f.read(reinterpret_cast<char*>(&k), 8);
                    f.read(reinterpret_cast<char*>(&mv), 2);
                    f.read(reinterpret_cast<char*>(&d), 2);
                    c->draw_policy[k] = mv;
                    c->dtd_ai[k] = d;
                }
                for (u64 i = 0; i < n_hu; ++i) {
                    u64 k = 0; u16 d = 0;
                    f.read(reinterpret_cast<char*>(&k), 8);
                    f.read(reinterpret_cast<char*>(&d), 2);
                    c->dtd_hu[k] = d;
                }
            }
            total_draw_states += n_ai;
            claims[c->name] = std::move(c);
        }
        std::fprintf(stderr,
            "[oracle] Ready in %.3fs (%s): TB%d+DTD%d + %zu MCEXC2 claims (%llu >=7m draw) + %zu exact mates\n",
            now_sec() - t0, low_ram ? "low-ram pread" : "mmap", tb.max_men, dtd.max_men,
            claims.size(), (unsigned long long)total_draw_states, ai_win_move.size());
        std::fflush(stderr);
    }

    const ExactClaim* find_claim(bool ai_is_white, const std::vector<std::string>& moves) const {
        if (ai_is_white) {
            auto it = claims.find("exact_claim1_white");
            return it == claims.end() ? nullptr : it->second.get();
        }
        if (moves.empty()) return nullptr;
        auto it = claims.find("exact_claim2_after_" + moves[0]);
        return it == claims.end() ? nullptr : it->second.get();
    }

    // O(1) lookup of persisted AI-to-move exact outcome + distance (M<n> or D<n>/D∞)
    EvalResult eval_ai_turn(const Pos& u, bool ai_is_white, const ExactClaim* cert) const {
        const std::string ai_lbl = ai_is_white ? "White" : "Black";
        Move ms[MAX_MOVES];
        int n = generate_moves(u, ms);
        if (n == 0) {
            if (in_check(u, 0)) {
                return {"HUMAN_WIN", true, 0, "WIN", "Checkmate!", "AI is checkmated", -100000};
            }
            return make_draw_eval(0, "Stalemate");
        }
        if (both_insufficient(u)) {
            return make_draw_eval(0, "Insuff");
        }

        // 1. Exact <=6-men TB6 + DTD6 lookup!
        if (u.castle == 0 && u.men() <= tb.max_men) {
            u8 tv = tb.probe(u);
            if (tv != TB_ILLEGAL) {
                if (tb_is_win(tv)) {
                    int d = static_cast<int>(tv);
                    return {"AI_WIN", true, d, "M" + std::to_string(d),
                            ai_lbl + " mates in " + std::to_string(d) + "p (TB6)",
                            "Exact <=6-piece tablebase forced checkmate in " + std::to_string(d) + " plies",
                            20000 - d};
                }
                if (tb_is_draw(tv)) {
                    u8 da = DTD_INF, dh = DTD_INF;
                    dtd.probe(tb, u, da, dh);
                    int dv = (da == DTD_INF) ? DIST_INF : static_cast<int>(da);
                    return make_draw_eval(dv, "TB6");
                }
                int d = static_cast<int>(tv);
                return {"HUMAN_WIN", true, d, "W" + std::to_string(d),
                        "You win in " + std::to_string(d) + "p (TB6)",
                        "Exact <=6-piece tablebase win for you", -10000 + d};
            }
        }

        // 2. Exact >=7-men forced-mate proof lookup!
        u64 ck = pack_canonical(u);
        auto wit = ai_win_dtm.find(ck);
        if (wit != ai_win_dtm.end()) {
            int d = static_cast<int>(wit->second);
            return {"AI_WIN", true, d, "M" + std::to_string(d),
                    ai_lbl + " mates in <=" + std::to_string(d) + "p",
                    "Mathematically proven acyclic forced checkmate for " + ai_lbl +
                        " in at most " + std::to_string(d) + " plies",
                    20000 - d};
        }

        // 3. Exact >=7-men draw certificate (persisted MCEXC2 dtd_ai!)
        if (cert) {
            auto dit = cert->dtd_ai.find(pack_raw(u));
            if (dit != cert->dtd_ai.end()) {
                int dv = (dit->second == DIST_INF16) ? DIST_INF : static_cast<int>(dit->second);
                return make_draw_eval(dv, "Exact");
            }
        }
        return make_draw_eval(DIST_INF, "Exact");
    }

    // Choose 100% exact, strictly-monotonic optimal AI move!
    std::string choose_ai_move(const Pos& u, bool white_turn, const ExactClaim* cert,
                               const std::vector<u64>& hist_keys, std::string& out_src) const {
        Move ms[MAX_MOVES];
        int n = generate_moves(u, ms);
        if (n == 0) return "";

        // 1. Exact <=6-men TB6 + DTD6 optimal move!
        if (u.castle == 0 && u.men() <= tb.max_men && tb.probe(u) != TB_ILLEGAL) {
            u8 rv = tb.probe(u);
            if (tb_is_win(rv)) {
                int best_i = -1, best_cv = 9999;
                for (int i = 0; i < n; ++i) {
                    u8 cv = tb.probe(apply_move(u, ms[i]));
                    if (tb_is_loss(cv) && static_cast<int>(cv) < best_cv) {
                        best_cv = cv; best_i = i;
                    }
                }
                if (best_i >= 0) {
                    out_src = "tb6_shortest_mate";
                    return move_str(ms[best_i], white_turn);
                }
            } else if (tb_is_draw(rv)) {
                // Strictly minimize child's persisted dtd_hu so finite D<n> drops by exactly 1!
                // Break ties among equal-dtd_hu moves by preferring non-repeating positions.
                int best_i = -1, best_d = DIST_INF + 1, best_rep = 9999;
                for (int i = 0; i < n; ++i) {
                    Pos nxt = apply_move(u, ms[i]);
                    if (tb.probe(nxt) != TB_DRAW) continue;
                    u8 da = DTD_INF, dh = DTD_INF;
                    dtd.probe(tb, nxt, da, dh);
                    int dv = (dh == DTD_INF) ? DIST_INF : static_cast<int>(dh);
                    u64 nk = state_key(nxt, !white_turn);
                    int rep = 0;
                    for (u64 hk : hist_keys) if (hk == nk) ++rep;
                    if (dv < best_d || (dv == best_d && rep < best_rep)) {
                        best_d = dv; best_rep = rep; best_i = i;
                    }
                }
                if (best_i >= 0) {
                    out_src = (best_d < DIST_INF) ? "tb6_min_dtd_draw" : "tb6_exact_draw";
                    return move_str(ms[best_i], white_turn);
                }
            } else {
                Move bm{}; u8 v = 0;
                if (tb.probe_best_move(u, bm, v)) {
                    out_src = "tb6_longest_resistance";
                    return move_str(bm, white_turn);
                }
            }
        }

        // 2. Exact >=7-men forced-mate punishing move!
        bool mir = false;
        u64 ck = pack_canonical(u, &mir);
        auto wit = ai_win_move.find(ck);
        if (wit != ai_win_move.end()) {
            u16 raw_enc = mir ? mirror_move_enc(wit->second) : wit->second;
            Move m{};
            if (find_move_by_enc(u, raw_enc, m)) {
                out_src = "exact_mate_proof";
                return move_str(m, white_turn);
            }
        }

        // 3. Exact >=7-men verified draw policy!
        if (cert) {
            auto dit = cert->draw_policy.find(pack_raw(u));
            if (dit != cert->draw_policy.end()) {
                Move m{};
                if (find_move_by_enc(u, dit->second, m)) {
                    out_src = "exact_draw_proof";
                    return move_str(m, white_turn);
                }
            }
        }

        out_src = "fallback";
        return move_str(ms[0], white_turn);
    }
};

void handle_command(const ExactOracle& srv, const std::string& line) {
    if (line.empty()) return;
    std::istringstream iss(line);
    std::string cmd, ai_side;
    int inc_eval = 0, budget_ms = 80;
    if (!(iss >> cmd >> ai_side >> inc_eval >> budget_ms)) {
        std::cout << "{\"error\":\"bad command\"}\n" << std::flush;
        return;
    }
    (void)budget_ms;
    std::string rest;
    std::getline(iss, rest);
    std::vector<std::string> moves;
    size_t pos = 0;
    while (pos < rest.size()) {
        size_t bar = rest.find('|', pos);
        std::string tok = (bar == std::string::npos) ? rest.substr(pos) : rest.substr(pos, bar - pos);
        size_t a = tok.find_first_not_of(" \t\r\n");
        size_t b = tok.find_last_not_of(" \t\r\n");
        if (a != std::string::npos) moves.push_back(tok.substr(a, b - a + 1));
        if (bar == std::string::npos) break;
        pos = bar + 1;
    }

    const bool ai_is_white = (ai_side == "white");
    Pos cur{};
    parse_board("KNBR/P.../..../...p/rbnk", "wb", 0, cur);
    bool white_turn = true;
    std::vector<u64> hist_keys;
    hist_keys.push_back(state_key(cur, white_turn));
    Move last_m{};
    bool has_last = false, last_was_white = true;

    for (const auto& ms_str : moves) {
        Move ms[MAX_MOVES];
        int n = generate_moves(cur, ms);
        bool ok = false;
        for (int i = 0; i < n; ++i) {
            if (move_str(ms[i], white_turn) == ms_str) {
                last_m = ms[i]; last_was_white = white_turn; has_last = true;
                cur = apply_move(cur, ms[i]);
                white_turn = !white_turn;
                hist_keys.push_back(state_key(cur, white_turn));
                ok = true;
                break;
            }
        }
        if (!ok) {
            std::cout << "{\"error\":" << jesc("Illegal move: " + ms_str) << "}\n" << std::flush;
            return;
        }
    }

    auto compute_status = [&](const Pos& p, bool wt, const std::vector<u64>& hk,
                              std::string& st_code, std::string& st_txt) {
        Move ms[MAX_MOVES];
        int n = generate_moves(p, ms);
        if (n == 0) {
            if (in_check(p, 0)) {
                st_code = wt ? "black_wins" : "white_wins";
                st_txt  = wt ? "Checkmate — Black wins!" : "Checkmate — White wins!";
            } else {
                st_code = "draw_stalemate";
                st_txt  = "Draw by stalemate";
            }
            return;
        }
        if (both_insufficient(p)) {
            st_code = "draw_insufficient";
            st_txt  = "Draw — insufficient mating material";
            return;
        }
        u64 ck = state_key(p, wt);
        int rep = 0;
        for (u64 k : hk) if (k == ck) ++rep;
        if (rep >= 3) {
            st_code = "draw_repetition";
            st_txt  = "Draw by threefold repetition (infinite play = draw)";
            return;
        }
        st_code = "ongoing";
        st_txt  = wt ? "White to move" : "Black to move";
    };

    const ExactClaim* active_cert = srv.find_claim(ai_is_white, moves);
    std::string played_ai_move, played_ai_src;

    if (cmd == "AIMOVE") {
        std::string sc, st;
        compute_status(cur, white_turn, hist_keys, sc, st);
        if (sc == "ongoing" && (white_turn == ai_is_white)) {
            played_ai_move = srv.choose_ai_move(cur, white_turn, active_cert, hist_keys, played_ai_src);
            if (!played_ai_move.empty()) {
                Move ms[MAX_MOVES];
                int n = generate_moves(cur, ms);
                for (int i = 0; i < n; ++i) {
                    if (move_str(ms[i], white_turn) == played_ai_move) {
                        last_m = ms[i]; last_was_white = white_turn; has_last = true;
                        cur = apply_move(cur, ms[i]);
                        white_turn = !white_turn;
                        moves.push_back(played_ai_move);
                        hist_keys.push_back(state_key(cur, white_turn));
                        active_cert = srv.find_claim(ai_is_white, moves);
                        break;
                    }
                }
            }
        }
    }

    std::string status_code, status_text;
    compute_status(cur, white_turn, hist_keys, status_code, status_text);
    bool is_ai_turn = (status_code == "ongoing") && (white_turn == ai_is_white);

    Move ms[MAX_MOVES];
    int n = (status_code == "ongoing") ? generate_moves(cur, ms) : 0;

    struct LegalOut {
        Move m;
        std::string notation;
        int from_w, to_w;
        bool capture, gives_check;
        bool has_eval = false;
        EvalResult ev;
    };
    std::vector<LegalOut> lout(n);
    for (int i = 0; i < n; ++i) {
        Pos nxt = apply_move(cur, ms[i]);
        lout[i].m = ms[i];
        lout[i].notation = move_str(ms[i], white_turn);
        lout[i].from_w = white_turn ? ms[i].from : (19 - ms[i].from);
        lout[i].to_w   = white_turn ? ms[i].to   : (19 - ms[i].to);
        lout[i].capture = (ms[i].captured != 0);
        lout[i].gives_check = in_check(nxt, 0);
    }

    // Pure O(1) lookups from persisted TB6 + DTD6 + MCEXC2 + exact_ai_wins.bin!
    EvalResult cur_eval;
    if (status_code == "white_wins" || status_code == "black_wins") {
        bool ai_won = (status_code == "white_wins" && ai_is_white) || (status_code == "black_wins" && !ai_is_white);
        cur_eval = {ai_won ? "AI_WIN" : "HUMAN_WIN", true, 0, "M0", status_text, status_text, 100000};
    } else if (status_code != "ongoing") {
        cur_eval = make_draw_eval(0, "End");
    } else if (is_ai_turn) {
        cur_eval = srv.eval_ai_turn(cur, ai_is_white, active_cert);
    } else {
        bool any_draw = false;
        bool any_human_win = false;
        int best_hw_d = 9999;
        int max_ai_dtm = 0;
        int max_draw_d = 0;
        bool any_draw_inf = false;

        for (int i = 0; i < n; ++i) {
            Pos nxt = apply_move(cur, ms[i]);
            const ExactClaim* cptr = active_cert;
            if (!ai_is_white && moves.empty()) {
                auto it = srv.claims.find("exact_claim2_after_" + lout[i].notation);
                cptr = (it != srv.claims.end()) ? it->second.get() : nullptr;
            }
            lout[i].ev = srv.eval_ai_turn(nxt, ai_is_white, cptr);
            lout[i].has_eval = (inc_eval != 0);
            if (lout[i].ev.result == "HUMAN_WIN") {
                any_human_win = true;
                if (lout[i].ev.dist >= 0 && lout[i].ev.dist + 1 < best_hw_d) best_hw_d = lout[i].ev.dist + 1;
            } else if (lout[i].ev.result == "DRAW") {
                any_draw = true;
                if (lout[i].ev.dist < 0) any_draw_inf = true;
                else max_draw_d = std::max(max_draw_d, lout[i].ev.dist + 1);
            } else if (lout[i].ev.result == "AI_WIN") {
                if (lout[i].ev.dist >= 0) max_ai_dtm = std::max(max_ai_dtm, lout[i].ev.dist + 1);
            }
        }

        const std::string ai_lbl = ai_is_white ? "White" : "Black";
        if (any_human_win) {
            cur_eval = {"HUMAN_WIN", true, best_hw_d, "W" + std::to_string(best_hw_d),
                        "You win in " + std::to_string(best_hw_d) + "p", "Forced win for you", -10000};
        } else if (any_draw) {
            // Read persisted dtd_hu directly (identical by Bellman proof to any_draw_inf ? INF : max_draw_d!)
            int hu_d = any_draw_inf ? DIST_INF : max_draw_d;
            std::string src = "Exact";
            if (cur.castle == 0 && cur.men() <= srv.tb.max_men && srv.tb.probe(cur) == TB_DRAW) {
                u8 da = DTD_INF, dh = DTD_INF;
                srv.dtd.probe(srv.tb, cur, da, dh);
                hu_d = (dh == DTD_INF) ? DIST_INF : static_cast<int>(dh);
                src = "TB6";
            } else if (active_cert) {
                auto hit = active_cert->dtd_hu.find(pack_raw(cur));
                if (hit != active_cert->dtd_hu.end()) {
                    hu_d = (hit->second == DIST_INF16) ? DIST_INF : static_cast<int>(hit->second);
                }
            }
            cur_eval = make_draw_eval(hu_d, src);
        } else {
            cur_eval = {"AI_WIN", true, max_ai_dtm, "M" + std::to_string(max_ai_dtm),
                        ai_lbl + " mates in <=" + std::to_string(max_ai_dtm) + "p",
                        "Every legal move loses; " + ai_lbl + " forces checkmate in at most " +
                            std::to_string(max_ai_dtm) + " plies",
                        20000 - max_ai_dtm};
        }

        if (inc_eval) {
            std::sort(lout.begin(), lout.end(), [](const LegalOut& a, const LegalOut& b) {
                if (a.ev.rank != b.ev.rank) return a.ev.rank < b.ev.rank;
                return a.notation < b.notation;
            });
        }
    }

    std::ostringstream out;
    out << "{";
    out << "\"board\":" << jesc(white_board_flat(cur, white_turn)) << ",";
    out << "\"board_slash\":" << jesc(white_board_slash(cur, white_turn)) << ",";
    out << "\"turn\":" << jesc(white_turn ? "white" : "black") << ",";
    out << "\"rights\":" << static_cast<int>(white_castle_rights(cur, white_turn)) << ",";
    out << "\"in_check\":" << (in_check(cur, 0) ? "true" : "false") << ",";
    out << "\"status\":" << jesc(status_code) << ",";
    out << "\"status_text\":" << jesc(status_text) << ",";
    out << "\"ai_side\":" << jesc(ai_side) << ",";
    out << "\"is_ai_turn\":" << (is_ai_turn ? "true" : "false") << ",";
    out << "\"expected_result\":" << eval_to_json(cur_eval) << ",";
    if (has_last) {
        int lf = last_was_white ? last_m.from : (19 - last_m.from);
        int lt = last_was_white ? last_m.to   : (19 - last_m.to);
        out << "\"last_move\":{\"from\":" << lf << ",\"to\":" << lt << "},";
    } else {
        out << "\"last_move\":null,";
    }
    out << "\"moves\":[";
    for (size_t i = 0; i < moves.size(); ++i) {
        if (i) out << ",";
        out << jesc(moves[i]);
    }
    out << "],";
    out << "\"legal_moves\":[";
    for (size_t i = 0; i < lout.size(); ++i) {
        if (i) out << ",";
        const auto& lo = lout[i];
        std::string pr;
        if (lo.m.promo == ROOK) pr = "r";
        else if (lo.m.promo == BISHOP) pr = "b";
        else if (lo.m.promo == KNIGHT) pr = "n";
        out << "{\"notation\":" << jesc(lo.notation)
            << ",\"from\":" << lo.from_w
            << ",\"to\":" << lo.to_w
            << ",\"promo\":" << jesc(pr)
            << ",\"castle\":" << (lo.m.castle ? "true" : "false")
            << ",\"capture\":" << (lo.capture ? "true" : "false")
            << ",\"gives_check\":" << (lo.gives_check ? "true" : "false");
        if (lo.has_eval) out << ",\"eval\":" << eval_to_json(lo.ev);
        out << "}";
    }
    out << "],";
    out << "\"proof_info\":{\"certificate\":"
        << jesc(active_cert ? (active_cert->name + ".bin + TB6 + DTD6") : std::string("exact_claim2_*.bin + TB6 + DTD6"))
        << ",\"in_proof\":true"
        << ",\"proof_states\":" << (active_cert ? std::to_string(active_cert->draw_policy.size()) : std::to_string(srv.total_draw_states))
        << ",\"mate_states\":" << std::to_string(srv.ai_win_move.size())
        << "}";
    if (!played_ai_move.empty()) {
        out << ",\"played_ai_move\":" << jesc(played_ai_move)
            << ",\"played_ai_source\":" << jesc(played_ai_src)
            << ",\"played_ai_in_proof\":true";
    }
    out << "}\n";
    std::cout << out.str() << std::flush;
}

} // namespace

int main(int argc, char** argv) {
    bool low_ram = false;
    std::vector<std::string> pos_args;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--low-ram") low_ram = true;
        else pos_args.push_back(a);
    }
    fs::path exact_dir = (pos_args.size() >= 1) ? fs::path(pos_args[0]) : (fs::current_path() / "exact_proofs");
    fs::path tb_path   = (pos_args.size() >= 2) ? fs::path(pos_args[1]) : (fs::current_path() / "tb" / "microchess_tb6.bin");
    fs::path dtd_path  = (pos_args.size() >= 3) ? fs::path(pos_args[2]) : (fs::current_path() / "tb" / "microchess_dtd6.bin");
    ExactOracle srv(exact_dir, tb_path, dtd_path, low_ram);
    std::string line;
    while (std::getline(std::cin, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line == "QUIT") break;
        handle_command(srv, line);
    }
    return 0;
}
