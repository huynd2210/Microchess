// Verification + fast Alpha-Beta / TT game-theoretic recon probe for Microchess.
#include "game.hpp"
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>

namespace {
using namespace mc;

constexpr int INF = 30000;
constexpr int MATE = 29000;
constexpr int PIECE_VAL[6] = {0, 120, 310, 320, 520, 0};

// Simple PST for 4x5 board (mover advances toward row 0).
constexpr int PAWN_PST[20] = {
      0,   0,   0,   0,
    180, 190, 190, 180,
     70,  85,  85,  70,
     20,  30,  30,  20,
      0,   0,   0,   0
};
constexpr int KNIGHT_PST[20] = {
    -20,  0,  0, -20,
      0, 20, 20,   0,
      5, 25, 25,   5,
      0, 15, 15,   0,
    -20, -5, -5, -20
};
constexpr int KING_PST[20] = {
    -15, -5, -5, -15,
     -5, 10, 10,  -5,
     -5, 10, 10,  -5,
     -5,  5,  5,  -5,
    -10,  0,  0, -10
};

int evaluate(const Pos& p) {
    if (cannot_be_mated(p, true) && cannot_be_mated(p, false)) return 0;
    int score = 0;
    for (int side = 0; side < 2; ++side) {
        int s = 0;
        Mask m = p.bb[side][PAWN];
        while (m) { int sq = std::countr_zero(m); m &= m - 1; s += PIECE_VAL[PAWN] + PAWN_PST[side ? 19 - sq : sq]; }
        m = p.bb[side][KNIGHT];
        while (m) { int sq = std::countr_zero(m); m &= m - 1; s += PIECE_VAL[KNIGHT] + KNIGHT_PST[side ? 19 - sq : sq]; }
        m = p.bb[side][BISHOP];
        while (m) { int sq = std::countr_zero(m); m &= m - 1; s += PIECE_VAL[BISHOP]; }
        m = p.bb[side][ROOK];
        while (m) { int sq = std::countr_zero(m); m &= m - 1; s += PIECE_VAL[ROOK]; }
        s += KING_PST[side ? 19 - p.ksq[side] : p.ksq[side]];
        score += (side == 0) ? s : -s;
    }
    score += 12; // tempo
    return score;
}

struct TTEntry {
    u64 key;
    int16_t score;
    u16 move;
    int8_t depth;
    u8 flag; // 1=EXACT, 2=LOWER, 3=UPPER
};

struct ABEngine {
    std::vector<TTEntry> tt;
    u64 mask;
    u64 nodes = 0;
    u64 path[128]{};

    explicit ABEngine(int log2_size = 22) : tt(size_t{1} << log2_size), mask((u64{1} << log2_size) - 1) {}

    static u64 mix(u64 x) {
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }

    int qsearch(const Pos& p, int alpha, int beta, int ply) {
        ++nodes;
        bool chk = in_check(p, 0);
        int stand = evaluate(p);
        if (!chk) {
            if (stand >= beta) return beta;
            if (stand > alpha) alpha = stand;
        }
        Move moves[MAX_MOVES];
        int n = generate_moves(p, moves);
        if (n == 0) return chk ? (-MATE + ply) : 0;
        if (ply >= 100) return stand;
        int scores[MAX_MOVES];
        int cnt = 0;
        Move filtered[MAX_MOVES];
        for (int i = 0; i < n; ++i) {
            if (!chk && !moves[i].captured && !moves[i].promo) continue;
            filtered[cnt] = moves[i];
            scores[cnt] = PIECE_VAL[moves[i].captured] * 10 - PIECE_VAL[moves[i].piece] + PIECE_VAL[moves[i].promo] * 10;
            ++cnt;
        }
        for (int i = 0; i < cnt; ++i) {
            int best = i;
            for (int j = i + 1; j < cnt; ++j) if (scores[j] > scores[best]) best = j;
            std::swap(filtered[i], filtered[best]);
            std::swap(scores[i], scores[best]);
            int sc = -qsearch(apply_move(p, filtered[i]), -beta, -alpha, ply + 1);
            if (sc >= beta) return beta;
            if (sc > alpha) alpha = sc;
        }
        return alpha;
    }

    int negamax(const Pos& p, int depth, int alpha, int beta, int ply) {
        ++nodes;
        u64 key = pack_canonical(p);
        for (int i = ply - 2; i >= 0; i -= 2) {
            if (path[i] == key) return 0; // repetition draw
        }
        if (cannot_be_mated(p, true) && cannot_be_mated(p, false)) return 0;

        int orig_alpha = alpha;
        TTEntry& te = tt[mix(key) & mask];
        u16 tt_move = 0;
        if (te.key == key) {
            tt_move = te.move;
            if (te.depth >= depth) {
                int sc = te.score;
                if (sc > MATE - 200) sc -= ply;
                else if (sc < -MATE + 200) sc += ply;
                if (te.flag == 1) return sc;
                if (te.flag == 2 && sc > alpha) alpha = sc;
                if (te.flag == 3 && sc < beta) beta = sc;
                if (alpha >= beta) return sc;
            }
        }

        if (depth <= 0 || ply >= 100) return qsearch(p, alpha, beta, ply);

        Move moves[MAX_MOVES];
        int n = generate_moves(p, moves);
        if (n == 0) return in_check(p, 0) ? (-MATE + ply) : 0;

        int mscores[MAX_MOVES];
        for (int i = 0; i < n; ++i) {
            int s = 0;
            if (moves[i].encode() == tt_move) s = 1'000'000;
            else {
                if (moves[i].captured) s += 10000 + PIECE_VAL[moves[i].captured] * 10 - PIECE_VAL[moves[i].piece];
                if (moves[i].promo) s += 8000 + PIECE_VAL[moves[i].promo] * 10;
                if (moves[i].castle) s += 500;
            }
            mscores[i] = s;
        }

        path[ply] = key;
        int best_score = -INF;
        u16 best_move = moves[0].encode();
        for (int i = 0; i < n; ++i) {
            int best = i;
            for (int j = i + 1; j < n; ++j) if (mscores[j] > mscores[best]) best = j;
            std::swap(moves[i], moves[best]);
            std::swap(mscores[i], mscores[best]);
            Pos nxt = apply_move(p, moves[i]);
            int ext = in_check(nxt, 0) ? 1 : 0;
            int sc = -negamax(nxt, depth - 1 + ext, -beta, -alpha, ply + 1);
            if (sc > best_score) {
                best_score = sc;
                best_move = moves[i].encode();
            }
            if (sc > alpha) alpha = sc;
            if (alpha >= beta) break;
        }

        te.key = key;
        int store = best_score;
        if (store > MATE - 200) store += ply;
        else if (store < -MATE + 200) store -= ply;
        te.score = static_cast<int16_t>(store);
        te.move = best_move;
        te.depth = static_cast<int8_t>(depth);
        te.flag = (best_score <= orig_alpha) ? 3 : (best_score >= beta) ? 2 : 1;
        return best_score;
    }

    std::string extract_pv(Pos p, int max_len) {
        std::string pv;
        bool white = true;
        std::vector<u64> seen;
        for (int i = 0; i < max_len; ++i) {
            bool mir = false;
            u64 key = pack_canonical(p, &mir);
            if (std::find(seen.begin(), seen.end(), key) != seen.end()) { pv += " [rep]"; break; }
            seen.push_back(key);
            const TTEntry& te = tt[mix(key) & mask];
            if (te.key != key || !te.move) break;
            Pos cp = mir ? mirror_h(p) : p;
            Move moves[MAX_MOVES];
            int n = generate_moves(cp, moves);
            bool found = false;
            for (int j = 0; j < n; ++j) {
                if (moves[j].encode() == te.move) {
                    Move m = moves[j];
                    if (mir) { m.from ^= 3; m.to ^= 3; }
                    if (!pv.empty()) pv += ' ';
                    pv += move_str(m, white);
                    p = apply_move(p, m);
                    white = !white;
                    found = true;
                    break;
                }
            }
            if (!found) break;
        }
        return pv;
    }
};

void run_self_tests() {
    Pos start{};
    parse_board("KNBR/P.../..../...p/rbnk", "wb", 0, start);
    constexpr u64 expected[7] = {1, 11, 95, 805, 6877, 57986, 556527};
    auto t0 = std::chrono::steady_clock::now();
    for (int d = 0; d <= 6; ++d) {
        u64 got = perft(start, d);
        std::printf("perft(%d) = %llu%s\n", d, (unsigned long long)got,
            (d <= 4 || d == 6) ? (got == expected[d] ? "  OK" : "  MISMATCH!") : "");
        if ((d <= 4 || d == 6) && got != expected[d]) std::exit(1);
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("perft(0..6) time: %.3f s (%.2f M leaves/s)\n", dt, 556527.0 / dt / 1e6);

    // Test pack/unpack roundtrip & horizontal mirror invariance across 10,000 random positions.
    std::mt19937_64 rng(42);
    Pos cur = start;
    u64 checked = 0, mirror_checked = 0;
    for (int step = 0; step < 10000; ++step) {
        u64 raw = pack_raw(cur);
        Pos dec = unpack(raw);
        if (pack_raw(dec) != raw) { std::fprintf(stderr, "pack/unpack mismatch!\n"); std::exit(1); }
        ++checked;
        if (cur.castle == 0) {
            Pos mh = mirror_h(cur);
            Move m1[MAX_MOVES], m2[MAX_MOVES];
            int n1 = generate_moves(cur, m1);
            int n2 = generate_moves(mh, m2);
            if (n1 != n2) { std::fprintf(stderr, "mirror move count mismatch!\n"); std::exit(1); }
            std::vector<u64> s1, s2;
            for (int i = 0; i < n1; ++i) s1.push_back(pack_canonical(apply_move(cur, m1[i])));
            for (int i = 0; i < n2; ++i) s2.push_back(pack_canonical(apply_move(mh, m2[i])));
            std::sort(s1.begin(), s1.end());
            std::sort(s2.begin(), s2.end());
            if (s1 != s2) { std::fprintf(stderr, "mirror child set mismatch!\n"); std::exit(1); }
            ++mirror_checked;
        }
        Move ms[MAX_MOVES];
        int n = generate_moves(cur, ms);
        if (n == 0 || (step % 40 == 39)) cur = start;
        else cur = apply_move(cur, ms[rng() % n]);
    }
    std::printf("Self-tests passed: %llu pack/unpack, %llu mirror-invariance checks\n",
        (unsigned long long)checked, (unsigned long long)mirror_checked);
}

} // namespace

int main(int argc, char** argv) {
    std::string board = "KNBR/P.../..../...p/rbnk";
    std::string castle = "wb";
    int turn = 0;
    bool show_moves = false;
    bool do_test = false;
    int perft_d = -1;
    int probe_depth = 0;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--board" && i + 1 < argc) board = argv[++i];
        else if ((a == "--castle" || a == "--castling") && i + 1 < argc) castle = argv[++i];
        else if (a == "--turn" && i + 1 < argc) turn = (std::string(argv[++i]) == "black") ? 1 : 0;
        else if (a == "--moves") show_moves = true;
        else if (a == "--test") do_test = true;
        else if (a == "--perft" && i + 1 < argc) perft_d = std::atoi(argv[++i]);
        else if (a == "--probe" && i + 1 < argc) probe_depth = std::atoi(argv[++i]);
    }

    if (do_test) { run_self_tests(); return 0; }

    Pos p{};
    if (!parse_board(board, castle, turn, p)) {
        std::fprintf(stderr, "invalid board\n");
        return 2;
    }

    if (show_moves) {
        Move ms[MAX_MOVES];
        int n = generate_moves(p, ms);
        for (int i = 0; i < n; ++i) std::printf("%s\n", move_str(ms[i], turn == 0).c_str());
        return 0;
    }
    if (perft_d >= 0) {
        std::printf("perft(%d)=%llu\n", perft_d, (unsigned long long)perft(p, perft_d));
        return 0;
    }
    if (probe_depth > 0) {
        ABEngine eng(23);
        Move ms[MAX_MOVES];
        int n = generate_moves(p, ms);
        std::printf("Probing %s (turn=%s, castle=%s) to depth %d...\n",
            board.c_str(), turn == 0 ? "white" : "black", castle.c_str(), probe_depth);
        for (int d = 2; d <= probe_depth; d += 2) {
            auto t0 = std::chrono::steady_clock::now();
            u64 n0 = eng.nodes;
            eng.path[0] = pack_canonical(p);
            int best_sc = -INF;
            int best_i = 0;
            std::vector<std::pair<int, int>> ranked;
            for (int i = 0; i < n; ++i) {
                Pos nxt = apply_move(p, ms[i]);
                int ext = in_check(nxt, 0) ? 1 : 0;
                int sc = -eng.negamax(nxt, d - 1 + ext, -INF, INF, 1);
                ranked.push_back({sc, i});
                if (sc > best_sc) { best_sc = sc; best_i = i; }
            }
            std::sort(ranked.begin(), ranked.end(), [](auto a, auto b) { return a.first > b.first; });
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::printf("d=%2d (%5.2fs, %7llu kN): best=%s (%+d)\n",
                d, dt, (unsigned long long)((eng.nodes - n0) / 1000),
                move_str(ms[best_i], turn == 0).c_str(), best_sc);
            if (d == probe_depth || d >= 10) {
                for (int k = 0; k < std::min(n, 6); ++k) {
                    int idx = ranked[k].second;
                    std::string pv = move_str(ms[idx], turn == 0) + " " + eng.extract_pv(apply_move(p, ms[idx]), 10);
                    std::printf("    %-12s %+6d  PV: %s\n", move_str(ms[idx], turn == 0).c_str(), ranked[k].first, pv.c_str());
                }
            }
            std::fflush(stdout);
        }
    }
    return 0;
}
