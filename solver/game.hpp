#pragma once
// Fast 20-bit bitboard Microchess (4x5) rules engine.
// Rules (exact match to reference_rules.py & README.md):
//   Board: 5 rows x 4 cols, sq = row * 4 + col (0=a5 .. 19=d1).
//   Normalized POV: mover always plays "us" advancing toward row 0.
//   After each move, board rotates 180 deg (sq -> 19 - sq) and colours swap.
//   Pieces: PAWN(1), KNIGHT(2), BISHOP(3), ROOK(4), KING(5). No queens.
//   Pawns: 1 step forward, diagonal captures, mandatory promo on row 0 to R/B/N. No double-step / EP.
//   Castling: mover king 19(d1) -> 17(b1), rook 16(a1) -> 18(c1); rights bit 0=mover, bit 1=opponent.
//   Cannot castle out of, through (18), or into (17) check. Moving king/home rook or capturing
//   opponent home rook (sq 3) permanently clears the corresponding castling right.
//   Checkmate = LOSS for mover; stalemate = DRAW; infinite play = DRAW.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>

namespace mc {

using u8  = std::uint8_t;
using u16 = std::uint16_t;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using Mask = std::uint32_t;

enum PieceType : u8 { EMPTY = 0, PAWN = 1, KNIGHT = 2, BISHOP = 3, ROOK = 4, KING = 5 };
constexpr u8 THEM = 8;
constexpr int KING_HOME = 19;
constexpr int ROOK_HOME = 16;
constexpr int THEIR_ROOK_HOME = 3;
constexpr int MAX_MOVES = 64;
constexpr Mask FULL_BOARD = 0xFFFFFu;

inline constexpr int kind(u8 p) { return p & 7; }
inline constexpr bool is_ours(u8 p) { return p != 0 && (p & THEM) == 0; }
inline constexpr bool is_theirs(u8 p) { return (p & THEM) != 0; }
inline constexpr Mask sq_bit(int sq) { return Mask{1} << sq; }
inline constexpr bool inside(int r, int c) { return r >= 0 && r < 5 && c >= 0 && c < 4; }

// Precomputed 4x5 bitboard geometry.
struct Geometry {
    std::array<Mask, 20> knight{};
    std::array<Mask, 20> king{};
    // pawn_attacks[0][sq]: squares attacked by OUR pawn on sq (toward row 0)
    // pawn_attacks[1][sq]: squares attacked by THEIR pawn on sq (toward row 4)
    std::array<std::array<Mask, 20>, 2> pawn_attacks{};
    // pawn_attackers[0][sq]: squares where OUR pawn attacks sq
    // pawn_attackers[1][sq]: squares where THEIR pawn attacks sq
    std::array<std::array<Mask, 20>, 2> pawn_attackers{};
    // ray[sq][dir]: 0=S(+4), 1=N(-4), 2=E(+1), 3=W(-1), 4=SE(+5), 5=SW(+3), 6=NE(-3), 7=NW(-5)
    std::array<std::array<Mask, 8>, 20> ray{};
    std::array<Mask, 20> queen_rays{}; // all 8 rays from sq

    constexpr Geometry() {
        constexpr int dr[8] = {1, -1, 0, 0, 1, 1, -1, -1};
        constexpr int dc[8] = {0, 0, 1, -1, 1, -1, 1, -1};
        constexpr int jdr[8] = {1, 1, -1, -1, 2, 2, -2, -2};
        constexpr int jdc[8] = {2, -2, 2, -2, 1, -1, 1, -1};
        for (int sq = 0; sq < 20; ++sq) {
            int r = sq / 4, c = sq % 4;
            for (int j = 0; j < 8; ++j) {
                int nr = r + jdr[j], nc = c + jdc[j];
                if (inside(nr, nc)) knight[sq] |= sq_bit(nr * 4 + nc);
            }
            for (int d = 0; d < 8; ++d) {
                int nr = r + dr[d], nc = c + dc[d];
                if (inside(nr, nc)) king[sq] |= sq_bit(nr * 4 + nc);
                while (inside(nr, nc)) {
                    ray[sq][d] |= sq_bit(nr * 4 + nc);
                    nr += dr[d];
                    nc += dc[d];
                }
                queen_rays[sq] |= ray[sq][d];
            }
            // Our pawn at sq attacks (r-1, c+-1)
            if (r > 0) {
                if (c > 0) pawn_attacks[0][sq] |= sq_bit((r - 1) * 4 + c - 1);
                if (c < 3) pawn_attacks[0][sq] |= sq_bit((r - 1) * 4 + c + 1);
            }
            // Their pawn at sq attacks (r+1, c+-1)
            if (r < 4) {
                if (c > 0) pawn_attacks[1][sq] |= sq_bit((r + 1) * 4 + c - 1);
                if (c < 3) pawn_attacks[1][sq] |= sq_bit((r + 1) * 4 + c + 1);
            }
            // Our pawn attacking sq stands at (r+1, c+-1)
            pawn_attackers[0][sq] = pawn_attacks[1][sq];
            // Their pawn attacking sq stands at (r-1, c+-1)
            pawn_attackers[1][sq] = pawn_attacks[0][sq];
        }
    }
};

inline constexpr Geometry GEOM{};

// Positive-step rays: d in {0(+4), 2(+1), 4(+5), 5(+3)} -> nearest blocker is LSB (countr_zero)
// Negative-step rays: d in {1(-4), 3(-1), 6(-3), 7(-5)} -> nearest blocker is MSB (31 - countl_zero)
inline Mask rook_attacks(int sq, Mask occ) {
    Mask r0 = GEOM.ray[sq][0], b0 = r0 & occ;
    if (b0) r0 ^= GEOM.ray[std::countr_zero(b0)][0];
    Mask r1 = GEOM.ray[sq][1], b1 = r1 & occ;
    if (b1) r1 ^= GEOM.ray[31 - std::countl_zero(b1)][1];
    Mask r2 = GEOM.ray[sq][2], b2 = r2 & occ;
    if (b2) r2 ^= GEOM.ray[std::countr_zero(b2)][2];
    Mask r3 = GEOM.ray[sq][3], b3 = r3 & occ;
    if (b3) r3 ^= GEOM.ray[31 - std::countl_zero(b3)][3];
    return r0 | r1 | r2 | r3;
}

inline Mask bishop_attacks(int sq, Mask occ) {
    Mask r4 = GEOM.ray[sq][4], b4 = r4 & occ;
    if (b4) r4 ^= GEOM.ray[std::countr_zero(b4)][4];
    Mask r5 = GEOM.ray[sq][5], b5 = r5 & occ;
    if (b5) r5 ^= GEOM.ray[std::countr_zero(b5)][5];
    Mask r6 = GEOM.ray[sq][6], b6 = r6 & occ;
    if (b6) r6 ^= GEOM.ray[31 - std::countl_zero(b6)][6];
    Mask r7 = GEOM.ray[sq][7], b7 = r7 & occ;
    if (b7) r7 ^= GEOM.ray[31 - std::countl_zero(b7)][7];
    return r4 | r5 | r6 | r7;
}

// Compact bitboard position (always from mover's POV: mover = side 0, opponent = side 1).
struct Pos {
    // bb[side][type]: type 1..5 (PAWN..KING); bb[side][0] = all pieces of side
    Mask bb[2][6]{};
    u8 ksq[2]{0, 0};
    u8 castle = 0; // bit 0: mover, bit 1: opponent

    Mask occ() const { return bb[0][0] | bb[1][0]; }
    int men() const { return std::popcount(occ()); }

    u8 piece_at(int sq) const {
        Mask m = sq_bit(sq);
        if (bb[0][0] & m) {
            for (u8 t = 1; t <= 5; ++t) if (bb[0][t] & m) return t;
        } else if (bb[1][0] & m) {
            for (u8 t = 1; t <= 5; ++t) if (bb[1][t] & m) return static_cast<u8>(t | THEM);
        }
        return EMPTY;
    }

    int piece_type_at(int side, int sq) const {
        Mask m = sq_bit(sq);
        for (int t = 1; t <= 5; ++t) if (bb[side][t] & m) return t;
        return EMPTY;
    }
};

// Bit-reverse lower 20 bits (rotates board 180 deg: sq -> 19 - sq).
inline Mask rot180_mask(Mask m) {
    // Fast bit reversal for 20-bit integer via 32-bit reverse >> 12.
    m = ((m & 0x55555555u) << 1) | ((m >> 1) & 0x55555555u);
    m = ((m & 0x33333333u) << 2) | ((m >> 2) & 0x33333333u);
    m = ((m & 0x0F0F0F0Fu) << 4) | ((m >> 4) & 0x0F0F0F0Fu);
    m = ((m & 0x00FF00FFu) << 8) | ((m >> 8) & 0x00FF00FFu);
    m = (m << 16) | (m >> 16);
    return m >> 12;
}

// Horizontal mirror on 4-wide board: sq -> sq ^ 3 (swaps cols 0<->3, 1<->2 in each 4-bit nibble).
inline Mask mirror_h_mask(Mask m) {
    m = ((m & 0x55555u) << 1) | ((m >> 1) & 0x55555u);
    m = ((m & 0x33333u) << 2) | ((m >> 2) & 0x33333u);
    return m;
}

inline Pos mirror_h(const Pos& p) {
    Pos r{};
    for (int s = 0; s < 2; ++s) {
        for (int t = 0; t <= 5; ++t) r.bb[s][t] = mirror_h_mask(p.bb[s][t]);
        r.ksq[s] = static_cast<u8>(p.ksq[s] ^ 3);
    }
    r.castle = p.castle; // only valid semantically when castle == 0
    return r;
}

inline Pos flip_pov(const Pos& p) {
    Pos r{};
    for (int t = 0; t <= 5; ++t) {
        r.bb[0][t] = rot180_mask(p.bb[1][t]);
        r.bb[1][t] = rot180_mask(p.bb[0][t]);
    }
    r.ksq[0] = static_cast<u8>(19 - p.ksq[1]);
    r.ksq[1] = static_cast<u8>(19 - p.ksq[0]);
    r.castle = static_cast<u8>(((p.castle & 1) << 1) | ((p.castle >> 1) & 1));
    return r;
}

inline bool attacked_by(const Pos& p, int sq, int by, Mask occ, Mask removed = 0) {
    Mask keep = ~removed;
    if (GEOM.pawn_attackers[by][sq] & p.bb[by][PAWN] & keep) return true;
    if (GEOM.knight[sq] & p.bb[by][KNIGHT] & keep) return true;
    if (GEOM.king[sq] & p.bb[by][KING] & keep) return true;
    if (p.bb[by][ROOK] & keep) {
        if (rook_attacks(sq, occ) & p.bb[by][ROOK] & keep) return true;
    }
    if (p.bb[by][BISHOP] & keep) {
        if (bishop_attacks(sq, occ) & p.bb[by][BISHOP] & keep) return true;
    }
    return false;
}

inline bool in_check(const Pos& p, int side = 0) {
    return attacked_by(p, p.ksq[side], 1 - side, p.occ());
}

inline Mask all_attacks(const Pos& p, int by) {
    Mask occ = p.occ();
    Mask att = GEOM.king[p.ksq[by]];
    Mask m = p.bb[by][PAWN];
    while (m) { int s = std::countr_zero(m); m &= m - 1; att |= GEOM.pawn_attacks[by][s]; }
    m = p.bb[by][KNIGHT];
    while (m) { int s = std::countr_zero(m); m &= m - 1; att |= GEOM.knight[s]; }
    m = p.bb[by][BISHOP];
    while (m) { int s = std::countr_zero(m); m &= m - 1; att |= bishop_attacks(s, occ); }
    m = p.bb[by][ROOK];
    while (m) { int s = std::countr_zero(m); m &= m - 1; att |= rook_attacks(s, occ); }
    return att;
}

struct Move {
    u8 from = 0;
    u8 to = 0;
    u8 piece = 0;    // moving PieceType
    u8 captured = 0; // captured PieceType (0 if quiet)
    u8 promo = 0;    // promoted PieceType (0 if none)
    u8 castle = 0;   // 1 if castling

    u16 encode() const {
        return static_cast<u16>(from | (to << 5) | (promo << 10) | (castle ? (1u << 13) : 0u));
    }
    bool operator==(const Move& o) const {
        return from == o.from && to == o.to && promo == o.promo && castle == o.castle;
    }
};

// Apply move and rotate POV to the next mover.
inline Pos apply_move(const Pos& p, const Move& m) {
    // Modify in mover's POV first, then rotate 180 and swap sides.
    Mask us[6], them[6];
    for (int t = 0; t <= 5; ++t) { us[t] = p.bb[0][t]; them[t] = p.bb[1][t]; }
    Mask fbit = sq_bit(m.from), tbit = sq_bit(m.to);
    u8 dst_piece = m.promo ? m.promo : m.piece;
    us[0] = (us[0] & ~fbit) | tbit;
    us[m.piece] &= ~fbit;
    us[dst_piece] |= tbit;
    if (m.captured) {
        them[0] &= ~tbit;
        them[m.captured] &= ~tbit;
    }
    if (m.castle) {
        Mask rchg = sq_bit(ROOK_HOME) | sq_bit(18);
        us[0] ^= rchg;
        us[ROOK] ^= rchg;
    }
    u8 rights = p.castle;
    if (m.piece == KING || (m.piece == ROOK && m.from == ROOK_HOME)) rights &= static_cast<u8>(~1u);
    if (m.to == THEIR_ROOK_HOME) rights &= static_cast<u8>(~2u);

    Pos nxt{};
    for (int t = 0; t <= 5; ++t) {
        nxt.bb[0][t] = rot180_mask(them[t]);
        nxt.bb[1][t] = rot180_mask(us[t]);
    }
    nxt.ksq[0] = static_cast<u8>(19 - p.ksq[1]);
    nxt.ksq[1] = static_cast<u8>(19 - (m.piece == KING ? m.to : p.ksq[0]));
    nxt.castle = static_cast<u8>(((rights & 1) << 1) | ((rights >> 1) & 1));
    return nxt;
}

// Generate all legal moves for mover (side 0).
inline int generate_moves(const Pos& p, Move* out) {
    int n = 0;
    const Mask us_all = p.bb[0][0];
    const Mask them_all = p.bb[1][0];
    const Mask occ = us_all | them_all;
    const Mask valid_dst = (~us_all & ~p.bb[1][KING]) & FULL_BOARD;
    const int ksq = p.ksq[0];
    const bool checked = attacked_by(p, ksq, 1, occ);
    const Mask sensitive = GEOM.queen_rays[ksq];

    auto try_emit = [&](int from, int to, u8 piece, u8 promo, u8 castle) {
        Mask fbit = sq_bit(from), tbit = sq_bit(to);
        Mask nocc = (occ & ~fbit) | tbit;
        if (castle) nocc ^= sq_bit(ROOK_HOME) | sq_bit(18);
        if (checked || piece == KING || (sensitive & fbit)) {
            if (attacked_by(p, piece == KING ? to : ksq, 1, nocc, tbit)) return;
        }
        u8 cap = (them_all & tbit) ? static_cast<u8>(p.piece_type_at(1, to)) : 0;
        out[n++] = {static_cast<u8>(from), static_cast<u8>(to), piece, cap, promo, castle};
    };

    // Pawns
    Mask pm = p.bb[0][PAWN];
    while (pm) {
        int from = std::countr_zero(pm);
        pm &= pm - 1;
        int push = from - 4;
        if (push >= 0 && !(occ & sq_bit(push))) {
            if (push < 4) {
                try_emit(from, push, PAWN, ROOK, 0);
                try_emit(from, push, PAWN, BISHOP, 0);
                try_emit(from, push, PAWN, KNIGHT, 0);
            } else {
                try_emit(from, push, PAWN, 0, 0);
            }
        }
        Mask caps = GEOM.pawn_attacks[0][from] & them_all & ~p.bb[1][KING];
        while (caps) {
            int to = std::countr_zero(caps);
            caps &= caps - 1;
            if (to < 4) {
                try_emit(from, to, PAWN, ROOK, 0);
                try_emit(from, to, PAWN, BISHOP, 0);
                try_emit(from, to, PAWN, KNIGHT, 0);
            } else {
                try_emit(from, to, PAWN, 0, 0);
            }
        }
    }

    // Knights
    Mask nm = p.bb[0][KNIGHT];
    while (nm) {
        int from = std::countr_zero(nm);
        nm &= nm - 1;
        Mask dst = GEOM.knight[from] & valid_dst;
        while (dst) {
            int to = std::countr_zero(dst);
            dst &= dst - 1;
            try_emit(from, to, KNIGHT, 0, 0);
        }
    }

    // Bishops
    Mask bm = p.bb[0][BISHOP];
    while (bm) {
        int from = std::countr_zero(bm);
        bm &= bm - 1;
        Mask dst = bishop_attacks(from, occ) & valid_dst;
        while (dst) {
            int to = std::countr_zero(dst);
            dst &= dst - 1;
            try_emit(from, to, BISHOP, 0, 0);
        }
    }

    // Rooks
    Mask rm = p.bb[0][ROOK];
    while (rm) {
        int from = std::countr_zero(rm);
        rm &= rm - 1;
        Mask dst = rook_attacks(from, occ) & valid_dst;
        while (dst) {
            int to = std::countr_zero(dst);
            dst &= dst - 1;
            try_emit(from, to, ROOK, 0, 0);
        }
    }

    // King
    {
        Mask dst = GEOM.king[ksq] & valid_dst;
        while (dst) {
            int to = std::countr_zero(dst);
            dst &= dst - 1;
            try_emit(ksq, to, KING, 0, 0);
        }
    }

    // Castling: king 19 -> 17, rook 16 -> 18
    if ((p.castle & 1) && !checked && ksq == KING_HOME && (p.bb[0][ROOK] & sq_bit(ROOK_HOME)) &&
        !(occ & (sq_bit(17) | sq_bit(18)))) {
        Mask transit = (occ & ~sq_bit(KING_HOME)) | sq_bit(18);
        if (!attacked_by(p, 18, 1, transit)) {
            try_emit(KING_HOME, 17, KING, 0, 1);
        }
    }

    return n;
}

// Exact 53-bit packing of Pos (collision-free, reversible).
// Bits 0..19:  occupancy mask (20 bits)
// Bits 20..26: king pair rank wk*(n-1) + bk - (bk > wk) (7 bits, < 90)
// Bits 27..50: up to 8 non-king pieces, 3 bits each (0..3 = our P/N/B/R, 4..7 = their P/N/B/R)
// Bits 51..52: castling rights (2 bits)
inline u64 pack_raw(const Pos& p) {
    Mask occ = p.occ();
    u64 key = occ;
    unsigned idx = 0, nk = 0, wk = 0, bk = 0;
    Mask m = occ;
    while (m) {
        int sq = std::countr_zero(m);
        m &= m - 1;
        if (sq == p.ksq[0]) wk = idx;
        else if (sq == p.ksq[1]) bk = idx;
        else {
            Mask b = sq_bit(sq);
            unsigned code;
            if (p.bb[0][0] & b) {
                code = static_cast<unsigned>(p.piece_type_at(0, sq) - 1);
            } else {
                code = static_cast<unsigned>(p.piece_type_at(1, sq) - 1 + 4);
            }
            key |= u64{code} << (27 + 3 * nk++);
        }
        ++idx;
    }
    unsigned pair = wk * (idx - 1) + bk - (bk > wk ? 1u : 0u);
    key |= u64{pair} << 20;
    key |= u64{p.castle} << 51;
    return key;
}

// Canonical 53-bit key: applies horizontal mirror when castle == 0 for a free 2x state-space cut.
// Sets *mirrored = true if horizontal mirror was chosen.
inline u64 pack_canonical(const Pos& p, bool* mirrored = nullptr) {
    u64 k0 = pack_raw(p);
    if (p.castle == 0) {
        u64 k1 = pack_raw(mirror_h(p));
        if (k1 < k0) {
            if (mirrored) *mirrored = true;
            return k1;
        }
    }
    if (mirrored) *mirrored = false;
    return k0;
}

inline Pos unpack(u64 key) {
    Pos p{};
    Mask occ = static_cast<Mask>(key & FULL_BOARD);
    unsigned n = static_cast<unsigned>(std::popcount(occ));
    unsigned pair = static_cast<unsigned>((key >> 20) & 127u);
    unsigned wk = pair / (n - 1);
    unsigned cbk = pair % (n - 1);
    unsigned bk = cbk + (cbk >= wk ? 1u : 0u);
    p.castle = static_cast<u8>((key >> 51) & 3u);
    unsigned idx = 0, nk = 0;
    Mask m = occ;
    while (m) {
        int sq = std::countr_zero(m);
        m &= m - 1;
        Mask b = sq_bit(sq);
        if (idx == wk) {
            p.bb[0][0] |= b; p.bb[0][KING] |= b; p.ksq[0] = static_cast<u8>(sq);
        } else if (idx == bk) {
            p.bb[1][0] |= b; p.bb[1][KING] |= b; p.ksq[1] = static_cast<u8>(sq);
        } else {
            unsigned code = static_cast<unsigned>((key >> (27 + 3 * nk++)) & 7u);
            int side = code >= 4 ? 1 : 0;
            int t = static_cast<int>((code & 3u) + 1);
            p.bb[side][0] |= b; p.bb[side][t] |= b;
        }
        ++idx;
    }
    return p;
}

inline u64 perft(const Pos& p, int depth) {
    if (depth == 0) return 1;
    Move moves[MAX_MOVES];
    int n = generate_moves(p, moves);
    if (depth == 1) return static_cast<u64>(n);
    u64 total = 0;
    for (int i = 0; i < n; ++i) total += perft(apply_move(p, moves[i]), depth - 1);
    return total;
}

// Insufficient mating material check for opponent (side = 1 if holder_to_move else 0).
// Returns true if opponent CANNOT ever checkmate holder regardless of play:
//   - Opponent has only bare king, OR
//   - Holder has bare king AND opponent has only 1 minor piece (K+N vs K or K+B vs K).
// Note: K+N vs K+P CAN checkmate (help-mate in corner!), so when holder has pieces, only bare opponent king is strictly unmatable.
inline bool cannot_be_mated(const Pos& p, bool holder_to_move) {
    const int holder = holder_to_move ? 0 : 1;
    const int opp = 1 - holder;
    const int opp_nonking = std::popcount(p.bb[opp][0]) - 1;
    if (opp_nonking == 0) return true;
    const int hold_nonking = std::popcount(p.bb[holder][0]) - 1;
    if (hold_nonking == 0 && opp_nonking == 1) {
        if ((p.bb[opp][KNIGHT] | p.bb[opp][BISHOP]) != 0) return true;
    }
    return false;
}

// Board parsing (same format as README.md: 5 rows from rank 5 down, lowercase=White).
// turn: 0=White, 1=Black. Returns POV-normalized Pos for the side to move.
inline bool parse_board(std::string_view text, std::string_view castle_str, int turn, Pos& out) {
    Pos white_pov{};
    int sq = 0;
    for (char ch : text) {
        if (ch == '/' || ch == '\n') continue;
        if (sq >= 20) return false;
        int side = (ch >= 'A' && ch <= 'Z') ? 1 : 0;
        char lo = side ? static_cast<char>(ch - 'A' + 'a') : ch;
        int t = EMPTY;
        if (lo == 'p') t = PAWN;
        else if (lo == 'n') t = KNIGHT;
        else if (lo == 'b') t = BISHOP;
        else if (lo == 'r') t = ROOK;
        else if (lo == 'k') t = KING;
        else if (lo != '.') return false;
        if (t != EMPTY) {
            white_pov.bb[side][0] |= sq_bit(sq);
            white_pov.bb[side][t] |= sq_bit(sq);
            if (t == KING) white_pov.ksq[side] = static_cast<u8>(sq);
        }
        ++sq;
    }
    if (sq != 20) return false;
    if (std::popcount(white_pov.bb[0][KING]) != 1 || std::popcount(white_pov.bb[1][KING]) != 1) return false;
    u8 c = 0;
    if (castle_str.find('w') != std::string_view::npos && white_pov.ksq[0] == KING_HOME && (white_pov.bb[0][ROOK] & sq_bit(ROOK_HOME))) c |= 1;
    if (castle_str.find('b') != std::string_view::npos && white_pov.ksq[1] == 0 && (white_pov.bb[1][ROOK] & sq_bit(THEIR_ROOK_HOME))) c |= 2;
    white_pov.castle = c;
    out = (turn == 0) ? white_pov : flip_pov(white_pov);
    // Side that just moved cannot be in check.
    if (in_check(out, 1)) return false;
    return true;
}

inline std::string move_str(const Move& m, bool white_pov = true) {
    auto sq_s = [&](int sq) {
        int s = white_pov ? sq : (19 - sq);
        std::string r;
        r += static_cast<char>('a' + (s % 4));
        r += static_cast<char>('5' - (s / 4));
        return r;
    };
    std::string out = sq_s(m.from) + sq_s(m.to);
    if (m.promo == ROOK) out += 'r';
    else if (m.promo == BISHOP) out += 'b';
    else if (m.promo == KNIGHT) out += 'n';
    if (m.castle) out += " (castle)";
    return out;
}

inline std::string board_str(const Pos& p) {
    std::string out;
    for (int i = 0; i < 20; ++i) {
        if (i && (i % 4) == 0) out += '/';
        u8 pc = p.piece_at(i);
        if (!pc) { out += '.'; continue; }
        char ch = ".pnbrk"[kind(pc)];
        if (is_theirs(pc)) ch = static_cast<char>(ch - 'a' + 'A');
        out += ch;
    }
    return out;
}

} // namespace mc
