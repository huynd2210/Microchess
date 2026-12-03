#pragma once
// Exact <=5-piece WDL + DTM Retrograde Tablebase schema and O(1) lookup for 4x5 Microchess.
//
// Covers every reachable canonical legal position with 2..5 pieces and castle == 0.
// Symmetry:
//   - Mover POV (180-deg rotation + colour swap, same as game.hpp)
//   - Horizontal mirror (sq -> sq ^ 3) forcing col(wk) in {0, 1} (exact 2:1, zero self-symmetric boards!)
//
// Byte encoding per position:
//   - 0, 2, 4, ..., 250 : LOSS in exactly v plies (checkmate = 0)
//   - 1, 3, 5, ..., 251 : WIN  in exactly v plies (mate-in-1 = 1)
//   - 252               : LOSS in >= 252 plies
//   - 253               : WIN  in >= 253 plies
//   - 254               : DRAW (exact under infinite-play-is-draw rules)
//   - 255               : ILLEGAL / UNINDEXED (not in TB5, e.g. castle != 0 or men > 5)

#include "game.hpp"
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

namespace mc {

constexpr u8 TB_LOSS_CAP = 252;
constexpr u8 TB_WIN_CAP  = 253;
constexpr u8 TB_DRAW     = 254;
constexpr u8 TB_ILLEGAL  = 255;

inline constexpr bool tb_is_win(u8 v)  { return v < TB_DRAW && (v & 1u) == 1u; }
inline constexpr bool tb_is_loss(u8 v) { return v < TB_DRAW && (v & 1u) == 0u; }
inline constexpr bool tb_is_draw(u8 v) { return v == TB_DRAW; }
inline constexpr bool tb_valid(u8 v)   { return v != TB_ILLEGAL; }

// Canonical piece-count order in slice signature:
//   0: wP, 1: bP, 2: wR, 3: wB, 4: wN, 5: bR, 6: bB, 7: bN
struct SliceInfo {
    u8 cnt[8]{};
    u8 men = 0;
    u8 total_pawns = 0;
    u16 dual_id = 0;
    u64 offset = 0;
    u64 size = 0;
    // Non-pawn group strides & counts for fast encode/decode
    u8 np_count = 0;      // number of active non-pawn groups
    u8 np_slot[6]{};      // which slot in 2..7
    u8 np_n[6]{};         // count (1 or 2)
    u8 np_rem[6]{};       // remaining free squares before placing this group
    u64 np_radix[6]{};    // radix of this group (rem or rem*(rem-1)/2)
};

class Tablebase {
public:
    static constexpr u16 NO_SLICE = 0xFFFFu;
    static constexpr int NUM_KING_PAIRS = 135;

    int max_men = 6;
    std::vector<SliceInfo> slices;
    std::vector<u16> sig_to_slice; // 65536 -> slice id or NO_SLICE
    u64 total_entries = 0;

    // Canonical king pairs (col(wk) < 2, bk not adjacent to wk)
    int16_t kp_to_idx[20][20]{};
    u8 idx_to_wk[NUM_KING_PAIRS]{};
    u8 idx_to_bk[NUM_KING_PAIRS]{};

    // Loaded flat WDL+DTM bytes (empty until allocated/loaded)
    std::vector<u8> data;
    const u8* view_ptr = nullptr; // points to data.data() or memory-mapped view
    bool low_ram_ = false;
#ifdef _WIN32
    HANDLE mmap_file_ = INVALID_HANDLE_VALUE;
    HANDLE mmap_handle_ = nullptr;
    const void* mmap_base_ = nullptr;
#else
    int mmap_fd_ = -1;
    void* mmap_base_ = nullptr;
    size_t mmap_len_ = 0;
#endif

    explicit Tablebase(int max_m = 6) : max_men(max_m) { init_schema(max_m); }
    ~Tablebase() { close_mmap(); }
    Tablebase(const Tablebase&) = delete;
    Tablebase& operator=(const Tablebase&) = delete;

    void close_mmap() {
#ifdef _WIN32
        if (mmap_base_) { UnmapViewOfFile(mmap_base_); mmap_base_ = nullptr; }
        if (mmap_handle_) { CloseHandle(mmap_handle_); mmap_handle_ = nullptr; }
        if (mmap_file_ != INVALID_HANDLE_VALUE) { CloseHandle(mmap_file_); mmap_file_ = INVALID_HANDLE_VALUE; }
#else
        if (mmap_base_) { munmap(mmap_base_, mmap_len_); mmap_base_ = nullptr; mmap_len_ = 0; }
        if (mmap_fd_ >= 0) { ::close(mmap_fd_); mmap_fd_ = -1; }
#endif
        low_ram_ = false;
        view_ptr = data.empty() ? nullptr : data.data();
    }

    bool loaded() const { return (view_ptr != nullptr || low_ram_) && total_entries > 0; }
    void bind_data_view() { low_ram_ = false; view_ptr = data.empty() ? nullptr : data.data(); }

    inline u8 read_entry(u64 global_idx) const {
        if (view_ptr) return view_ptr[global_idx];
        u8 v = TB_ILLEGAL;
        u64 off = 24 + global_idx;
#ifdef _WIN32
        OVERLAPPED ov{};
        ov.Offset = static_cast<DWORD>(off & 0xFFFFFFFFULL);
        ov.OffsetHigh = static_cast<DWORD>(off >> 32);
        DWORD got = 0;
        if (!ReadFile(mmap_file_, &v, 1, &got, &ov) || got != 1) return TB_ILLEGAL;
#else
        if (::pread(mmap_fd_, &v, 1, static_cast<off_t>(off)) != 1) return TB_ILLEGAL;
#endif
        return v;
    }

    static inline u16 pack_sig(const u8 c[8]) {
        u16 s = 0;
        for (int i = 0; i < 8; ++i) s |= static_cast<u16>((c[i] & 3u) << (2 * i));
        return s;
    }

    static inline u16 dual_sig(const u8 c[8]) {
        u8 d[8] = {c[1], c[0], c[5], c[6], c[7], c[2], c[3], c[4]};
        return pack_sig(d);
    }

    void init_schema(int max_m = 6) {
        max_men = max_m;
        slices.clear();
        sig_to_slice.assign(65536, NO_SLICE);

        // 1. Canonical king pairs
        for (int a = 0; a < 20; ++a)
            for (int b = 0; b < 20; ++b)
                kp_to_idx[a][b] = -1;
        int kp = 0;
        for (int wk = 0; wk < 20; ++wk) {
            if ((wk & 3) >= 2) continue;
            for (int bk = 0; bk < 20; ++bk) {
                if (bk == wk) continue;
                if (GEOM.king[wk] & sq_bit(bk)) continue;
                kp_to_idx[wk][bk] = static_cast<int16_t>(kp);
                idx_to_wk[kp] = static_cast<u8>(wk);
                idx_to_bk[kp] = static_cast<u8>(bk);
                ++kp;
            }
        }
        // kp == NUM_KING_PAIRS (135)

        // 2. Enumerate all reachable 2..5-men signatures in dependency order:
        //    outer: men = 2..5, inner: total_pawns = 0..2
        auto valid_side = [](int r, int b, int n, int p) -> bool {
            if (p > 1 || r > 2 || b > 2 || n > 2) return false;
            int excess = (r > 1 ? r - 1 : 0) + (b > 1 ? b - 1 : 0) + (n > 1 ? n - 1 : 0);
            return (excess + p) <= 1;
        };

        u64 off = 0;
        for (int men = 2; men <= max_men; ++men) {
            int extra = men - 2;
            for (int tp = 0; tp <= 2; ++tp) {
                if (tp > extra) continue;
                for (int wP = 0; wP <= 1; ++wP) {
                    int bP = tp - wP;
                    if (bP < 0 || bP > 1) continue;
                    int np_total = extra - tp;
                    for (int wR = 0; wR <= 2; ++wR)
                    for (int wB = 0; wB <= 2; ++wB)
                    for (int wN = 0; wN <= 2; ++wN) {
                        if (!valid_side(wR, wB, wN, wP)) continue;
                        int w_np = wR + wB + wN;
                        if (w_np > np_total) continue;
                        for (int bR = 0; bR <= 2; ++bR)
                        for (int bB = 0; bB <= 2; ++bB)
                        for (int bN = 0; bN <= 2; ++bN) {
                            if (w_np + bR + bB + bN != np_total) continue;
                            if (!valid_side(bR, bB, bN, bP)) continue;

                            SliceInfo si{};
                            si.cnt[0] = static_cast<u8>(wP);
                            si.cnt[1] = static_cast<u8>(bP);
                            si.cnt[2] = static_cast<u8>(wR);
                            si.cnt[3] = static_cast<u8>(wB);
                            si.cnt[4] = static_cast<u8>(wN);
                            si.cnt[5] = static_cast<u8>(bR);
                            si.cnt[6] = static_cast<u8>(bB);
                            si.cnt[7] = static_cast<u8>(bN);
                            si.men = static_cast<u8>(men);
                            si.total_pawns = static_cast<u8>(tp);

                            u64 sz = static_cast<u64>(NUM_KING_PAIRS);
                            if (wP) sz *= 12;
                            if (bP) sz *= 12;
                            int rem = 20 - 2 - tp;
                            for (int slot = 2; slot < 8; ++slot) {
                                u8 c = si.cnt[slot];
                                if (c == 0) continue;
                                int g = si.np_count++;
                                si.np_slot[g] = static_cast<u8>(slot);
                                si.np_n[g] = c;
                                si.np_rem[g] = static_cast<u8>(rem);
                                u64 rad = (c == 1) ? static_cast<u64>(rem)
                                                   : static_cast<u64>(rem * (rem - 1) / 2);
                                si.np_radix[g] = rad;
                                sz *= rad;
                                rem -= c;
                            }
                            si.offset = off;
                            si.size = sz;
                            off += sz;

                            u16 id = static_cast<u16>(slices.size());
                            sig_to_slice[pack_sig(si.cnt)] = id;
                            slices.push_back(si);
                        }
                    }
                }
            }
        }
        total_entries = off;

        for (auto& si : slices) {
            si.dual_id = sig_to_slice[dual_sig(si.cnt)];
        }
    }

    // Encode a legal Pos (castle == 0, men <= 5) into (slice_id, local_idx).
    // Automatically applies horizontal mirror if col(wk) >= 2.
    inline bool encode(const Pos& raw_p, u16& out_slice, u64& out_idx) const {
        if (raw_p.castle != 0) return false;
        // Pawns must be on ranks 1..3 (squares 4..15)
        if ((raw_p.bb[0][PAWN] | raw_p.bb[1][PAWN]) & 0xF000Fu) return false;

        u8 cnt[8] = {
            static_cast<u8>(std::popcount(raw_p.bb[0][PAWN])),
            static_cast<u8>(std::popcount(raw_p.bb[1][PAWN])),
            static_cast<u8>(std::popcount(raw_p.bb[0][ROOK])),
            static_cast<u8>(std::popcount(raw_p.bb[0][BISHOP])),
            static_cast<u8>(std::popcount(raw_p.bb[0][KNIGHT])),
            static_cast<u8>(std::popcount(raw_p.bb[1][ROOK])),
            static_cast<u8>(std::popcount(raw_p.bb[1][BISHOP])),
            static_cast<u8>(std::popcount(raw_p.bb[1][KNIGHT]))
        };
        if (cnt[0] > 1 || cnt[1] > 1 || cnt[2] > 2 || cnt[3] > 2 || cnt[4] > 2 ||
            cnt[5] > 2 || cnt[6] > 2 || cnt[7] > 2) return false;
        u16 sid = sig_to_slice[pack_sig(cnt)];
        if (sid == NO_SLICE) return false;

        const bool mir = ((raw_p.ksq[0] & 3) >= 2);
        const Pos p = mir ? mirror_h(raw_p) : raw_p;

        int kp = kp_to_idx[p.ksq[0]][p.ksq[1]];
        if (kp < 0) return false;

        const SliceInfo& si = slices[sid];
        u64 idx = static_cast<u64>(kp);
        Mask occ = sq_bit(p.ksq[0]) | sq_bit(p.ksq[1]);

        if (si.cnt[0]) {
            int sq = std::countr_zero(p.bb[0][PAWN]);
            idx = idx * 12 + static_cast<u64>(sq - 4);
            occ |= sq_bit(sq);
        }
        if (si.cnt[1]) {
            int sq = std::countr_zero(p.bb[1][PAWN]);
            idx = idx * 12 + static_cast<u64>(sq - 4);
            occ |= sq_bit(sq);
        }

        static constexpr int SLOT_SIDE[8] = {0, 1, 0, 0, 0, 1, 1, 1};
        static constexpr int SLOT_TYPE[8] = {PAWN, PAWN, ROOK, BISHOP, KNIGHT, ROOK, BISHOP, KNIGHT};

        for (int g = 0; g < si.np_count; ++g) {
            int sl = si.np_slot[g];
            Mask m = p.bb[SLOT_SIDE[sl]][SLOT_TYPE[sl]];
            if (si.np_n[g] == 1) {
                int sq = std::countr_zero(m);
                int r = sq - std::popcount(occ & ((Mask{1} << sq) - 1));
                idx = idx * si.np_radix[g] + static_cast<u64>(r);
                occ |= sq_bit(sq);
            } else {
                int sq1 = std::countr_zero(m);
                m &= m - 1;
                int sq2 = std::countr_zero(m);
                int r1 = sq1 - std::popcount(occ & ((Mask{1} << sq1) - 1));
                int r2 = sq2 - std::popcount(occ & ((Mask{1} << sq2) - 1));
                u64 comb = static_cast<u64>(r2 * (r2 - 1) / 2 + r1);
                idx = idx * si.np_radix[g] + comb;
                occ |= sq_bit(sq1) | sq_bit(sq2);
            }
        }

        out_slice = sid;
        out_idx = idx;
        return true;
    }

    // Decode (slice_id, local_idx) to canonical Pos (castle == 0).
    // Returns false if overlapping pawn/king or opponent-in-check (illegal position).
    inline bool decode(u16 sid, u64 idx, Pos& out) const {
        const SliceInfo& si = slices[sid];
        u64 np_val[6]{};
        for (int g = si.np_count - 1; g >= 0; --g) {
            np_val[g] = idx % si.np_radix[g];
            idx /= si.np_radix[g];
        }
        int bp_sq = -1, wp_sq = -1;
        if (si.cnt[1]) { bp_sq = static_cast<int>(idx % 12) + 4; idx /= 12; }
        if (si.cnt[0]) { wp_sq = static_cast<int>(idx % 12) + 4; idx /= 12; }
        int kp = static_cast<int>(idx);
        int wk = idx_to_wk[kp];
        int bk = idx_to_bk[kp];

        Mask occ = sq_bit(wk) | sq_bit(bk);
        if (wp_sq >= 0) {
            Mask b = sq_bit(wp_sq);
            if (occ & b) return false;
            occ |= b;
        }
        if (bp_sq >= 0) {
            Mask b = sq_bit(bp_sq);
            if (occ & b) return false;
            occ |= b;
        }

        out = Pos{};
        out.ksq[0] = static_cast<u8>(wk);
        out.ksq[1] = static_cast<u8>(bk);
        out.bb[0][KING] = sq_bit(wk); out.bb[0][0] = sq_bit(wk);
        out.bb[1][KING] = sq_bit(bk); out.bb[1][0] = sq_bit(bk);
        if (wp_sq >= 0) { out.bb[0][PAWN] = sq_bit(wp_sq); out.bb[0][0] |= sq_bit(wp_sq); }
        if (bp_sq >= 0) { out.bb[1][PAWN] = sq_bit(bp_sq); out.bb[1][0] |= sq_bit(bp_sq); }

        // Build free-square lookup list for remaining non-pawn groups
        static constexpr int SLOT_SIDE[8] = {0, 1, 0, 0, 0, 1, 1, 1};
        static constexpr int SLOT_TYPE[8] = {PAWN, PAWN, ROOK, BISHOP, KNIGHT, ROOK, BISHOP, KNIGHT};

        if (si.np_count > 0) {
            u8 free_sq[20];
            int nfree = 0;
            Mask fm = (~occ) & FULL_BOARD;
            while (fm) {
                free_sq[nfree++] = static_cast<u8>(std::countr_zero(fm));
                fm &= fm - 1;
            }
            for (int g = 0; g < si.np_count; ++g) {
                int sl = si.np_slot[g];
                int side = SLOT_SIDE[sl];
                int pt = SLOT_TYPE[sl];
                if (si.np_n[g] == 1) {
                    int r = static_cast<int>(np_val[g]);
                    int sq = free_sq[r];
                    Mask b = sq_bit(sq);
                    out.bb[side][pt] |= b;
                    out.bb[side][0] |= b;
                    // Remove r from free_sq preserving ascending order
                    for (int k = r; k + 1 < nfree; ++k) free_sq[k] = free_sq[k + 1];
                    --nfree;
                } else {
                    int comb = static_cast<int>(np_val[g]);
                    // Find r2 such that r2*(r2-1)/2 <= comb
                    int r2 = 1;
                    while ((r2 + 1) * r2 / 2 <= comb) ++r2;
                    int r1 = comb - r2 * (r2 - 1) / 2;
                    int sq1 = free_sq[r1], sq2 = free_sq[r2];
                    Mask b = sq_bit(sq1) | sq_bit(sq2);
                    out.bb[side][pt] |= b;
                    out.bb[side][0] |= b;
                    // Remove r2 then r1
                    for (int k = r2; k + 1 < nfree; ++k) free_sq[k] = free_sq[k + 1];
                    --nfree;
                    for (int k = r1; k + 1 < nfree; ++k) free_sq[k] = free_sq[k + 1];
                    --nfree;
                }
            }
        }

        // Legal position check: opponent king cannot be in check on our turn.
        if (in_check(out, 1)) return false;
        return true;
    }

    inline u8 probe(const Pos& p) const {
        if (!loaded()) return TB_ILLEGAL;
        u16 sid; u64 idx;
        if (!encode(p, sid, idx)) return TB_ILLEGAL;
        return read_entry(slices[sid].offset + idx);
    }

    // Probe exact optimal move & value for a TB5 position.
    // Returns false if position is not in TB5 or has no legal moves.
    inline bool probe_best_move(const Pos& p, Move& out_move, u8& out_val) const {
        u8 v = probe(p);
        if (v == TB_ILLEGAL) return false;
        out_val = v;
        Move ms[MAX_MOVES];
        int n = generate_moves(p, ms);
        if (n == 0) return false;

        int best_i = -1;
        int best_score = -1000000;
        for (int i = 0; i < n; ++i) {
            Pos nxt = apply_move(p, ms[i]);
            u8 cv = probe(nxt);
            if (cv == TB_ILLEGAL) return false;
            int sc = 0;
            if (tb_is_loss(cv)) {
                // Winning move! Prefer shortest mate (smallest cv).
                sc = 100000 - static_cast<int>(cv);
            } else if (tb_is_draw(cv)) {
                sc = 0;
            } else {
                // Losing move! Prefer longest resistance (largest cv).
                sc = -100000 + static_cast<int>(cv);
            }
            if (sc > best_score) {
                best_score = sc;
                best_i = i;
            }
        }
        if (best_i < 0) return false;
        out_move = ms[best_i];
        return true;
    }

    bool save(const std::string& path) const {
        if (data.size() != total_entries || total_entries == 0) return false;
        std::ofstream f(path, std::ios::binary);
        if (!f) return false;
        const char magic[8] = {'M', 'C', 'T', 'B', 'X', '\0', '\0', '\0'};
        u32 ver = static_cast<u32>(max_men);
        u32 ns = static_cast<u32>(slices.size());
        u64 tb = total_entries;
        f.write(magic, 8);
        f.write(reinterpret_cast<const char*>(&ver), 4);
        f.write(reinterpret_cast<const char*>(&ns), 4);
        f.write(reinterpret_cast<const char*>(&tb), 8);
        f.write(reinterpret_cast<const char*>(data.data()), static_cast<std::streamsize>(data.size()));
        return f.good();
    }

    bool load(const std::string& path) {
        std::ifstream f(path, std::ios::binary);
        if (!f) return false;
        char magic[8]{};
        u32 ver = 0, ns = 0;
        u64 tb = 0;
        f.read(magic, 8);
        f.read(reinterpret_cast<char*>(&ver), 4);
        f.read(reinterpret_cast<char*>(&ns), 4);
        f.read(reinterpret_cast<char*>(&tb), 8);
        if (!f) return false;
        if (std::memcmp(magic, "MCTBX\0\0\0", 8) == 0) {
            init_schema(static_cast<int>(ver));
        } else if (std::memcmp(magic, "MCTB5\0\0\0", 8) == 0 && ver == 1) {
            init_schema(5);
        } else {
            return false;
        }
        if (ns != slices.size() || tb != total_entries) return false;
        data.resize(total_entries);
        f.read(reinterpret_cast<char*>(data.data()), static_cast<std::streamsize>(total_entries));
        if (!f) { data.clear(); view_ptr = nullptr; return false; }
        view_ptr = data.data();
        return true;
    }

    // Instant zero-copy read-only memory-mapped loader (Windows & Linux/POSIX).
    bool load_mmap(const std::string& path) {
        close_mmap();
        data.clear();
#ifdef _WIN32
        HANDLE hf = CreateFileA(path.c_str(), GENERIC_READ, FILE_SHARE_READ, nullptr,
                                OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
        if (hf == INVALID_HANDLE_VALUE) return false;
        LARGE_INTEGER fsz{};
        if (!GetFileSizeEx(hf, &fsz) || fsz.QuadPart < 24) { CloseHandle(hf); return false; }
        HANDLE hm = CreateFileMappingA(hf, nullptr, PAGE_READONLY, 0, 0, nullptr);
        if (!hm) { CloseHandle(hf); return false; }
        const void* base = MapViewOfFile(hm, FILE_MAP_READ, 0, 0, 0);
        if (!base) { CloseHandle(hm); CloseHandle(hf); return false; }

        const u8* b = static_cast<const u8*>(base);
        u32 ver = 0, ns = 0; u64 tb = 0;
        std::memcpy(&ver, b + 8, 4);
        std::memcpy(&ns, b + 12, 4);
        std::memcpy(&tb, b + 16, 8);
        if (std::memcmp(b, "MCTBX\0\0\0", 8) == 0) init_schema(static_cast<int>(ver));
        else if (std::memcmp(b, "MCTB5\0\0\0", 8) == 0 && ver == 1) init_schema(5);
        else { UnmapViewOfFile(base); CloseHandle(hm); CloseHandle(hf); return false; }
        if (ns != slices.size() || tb != total_entries ||
            static_cast<u64>(fsz.QuadPart) < 24 + total_entries) {
            UnmapViewOfFile(base); CloseHandle(hm); CloseHandle(hf); return false;
        }
        mmap_file_ = hf; mmap_handle_ = hm; mmap_base_ = base;
        view_ptr = b + 24;
        return true;
#else
        int fd = ::open(path.c_str(), O_RDONLY);
        if (fd < 0) return false;
        struct stat st{};
        if (::fstat(fd, &st) != 0 || st.st_size < 24) { ::close(fd); return false; }
        void* base = ::mmap(nullptr, static_cast<size_t>(st.st_size), PROT_READ, MAP_PRIVATE, fd, 0);
        if (base == MAP_FAILED) { ::close(fd); return false; }
        const u8* b = static_cast<const u8*>(base);
        u32 ver = 0, ns = 0; u64 tb = 0;
        std::memcpy(&ver, b + 8, 4);
        std::memcpy(&ns, b + 12, 4);
        std::memcpy(&tb, b + 16, 8);
        if (std::memcmp(b, "MCTBX\0\0\0", 8) == 0) init_schema(static_cast<int>(ver));
        else if (std::memcmp(b, "MCTB5\0\0\0", 8) == 0 && ver == 1) init_schema(5);
        else { ::munmap(base, static_cast<size_t>(st.st_size)); ::close(fd); return false; }
        if (ns != slices.size() || tb != total_entries ||
            static_cast<u64>(st.st_size) < 24 + total_entries) {
            ::munmap(base, static_cast<size_t>(st.st_size)); ::close(fd); return false;
        }
        mmap_fd_ = fd; mmap_base_ = base; mmap_len_ = static_cast<size_t>(st.st_size);
        view_ptr = b + 24;
        return true;
#endif
    }

    // Ultra-low-RAM direct random-access reader (uses 0 bytes of table RAM; ideal for 512 MB containers!).
    bool load_low_ram(const std::string& path) {
        close_mmap();
        data.clear();
        u8 hdr[24]{};
        u64 file_sz = 0;
#ifdef _WIN32
        HANDLE hf = CreateFileA(path.c_str(), GENERIC_READ, FILE_SHARE_READ, nullptr,
                                OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL | FILE_FLAG_RANDOM_ACCESS, nullptr);
        if (hf == INVALID_HANDLE_VALUE) return false;
        LARGE_INTEGER fsz{};
        DWORD got = 0;
        if (!GetFileSizeEx(hf, &fsz) || fsz.QuadPart < 24 || !ReadFile(hf, hdr, 24, &got, nullptr) || got != 24) {
            CloseHandle(hf); return false;
        }
        file_sz = static_cast<u64>(fsz.QuadPart);
#else
        int fd = ::open(path.c_str(), O_RDONLY);
        if (fd < 0) return false;
        struct stat st{};
        if (::fstat(fd, &st) != 0 || st.st_size < 24 || ::pread(fd, hdr, 24, 0) != 24) {
            ::close(fd); return false;
        }
        file_sz = static_cast<u64>(st.st_size);
#endif
        u32 ver = 0, ns = 0; u64 tb = 0;
        std::memcpy(&ver, hdr + 8, 4);
        std::memcpy(&ns, hdr + 12, 4);
        std::memcpy(&tb, hdr + 16, 8);
        bool ok = false;
        if (std::memcmp(hdr, "MCTBX\0\0\0", 8) == 0) { init_schema(static_cast<int>(ver)); ok = true; }
        else if (std::memcmp(hdr, "MCTB5\0\0\0", 8) == 0 && ver == 1) { init_schema(5); ok = true; }
        if (!ok || ns != slices.size() || tb != total_entries || file_sz < 24 + total_entries) {
#ifdef _WIN32
            CloseHandle(hf);
#else
            ::close(fd);
#endif
            return false;
        }
#ifdef _WIN32
        mmap_file_ = hf;
#else
        mmap_fd_ = fd;
#endif
        low_ram_ = true;
        view_ptr = nullptr;
        return true;
    }
};

using Tablebase5 = Tablebase;

// ============================================================================
// Exact Minimax Distance-to-Terminal-Draw (DTD) Tablebase (mmap + low-RAM pread)
// ============================================================================
constexpr u8 DTD_CAP = 254u; // >= 254 plies (finite)
constexpr u8 DTD_INF = 255u; // true infinite play / repetition draw (D∞)

class DTDTable {
public:
    int max_men = 6;
    u64 total_entries = 0;
    u64 num_draw = 0;
    u64 off_bits_ = 0, off_pref_ = 0, off_ai_ = 0, off_hu_ = 0;
    bool low_ram_ = false;

    const u64* draw_bits = nullptr;
    const u32* block_prefix = nullptr;
    const u8*  dtd_ai = nullptr;
    const u8*  dtd_hu = nullptr;

    std::vector<u8> owned_buf;
#ifdef _WIN32
    HANDLE mmap_file_ = INVALID_HANDLE_VALUE;
    HANDLE mmap_handle_ = nullptr;
    const void* mmap_base_ = nullptr;
#else
    int mmap_fd_ = -1;
    void* mmap_base_ = nullptr;
    size_t mmap_len_ = 0;
#endif

    DTDTable() = default;
    ~DTDTable() { close(); }
    DTDTable(const DTDTable&) = delete;
    DTDTable& operator=(const DTDTable&) = delete;

    bool loaded() const { return (dtd_ai != nullptr || low_ram_) && num_draw > 0; }

    void close() {
#ifdef _WIN32
        if (mmap_base_) { UnmapViewOfFile(mmap_base_); mmap_base_ = nullptr; }
        if (mmap_handle_) { CloseHandle(mmap_handle_); mmap_handle_ = nullptr; }
        if (mmap_file_ != INVALID_HANDLE_VALUE) { CloseHandle(mmap_file_); mmap_file_ = INVALID_HANDLE_VALUE; }
#else
        if (mmap_base_) { ::munmap(mmap_base_, mmap_len_); mmap_base_ = nullptr; mmap_len_ = 0; }
        if (mmap_fd_ >= 0) { ::close(mmap_fd_); mmap_fd_ = -1; }
#endif
        owned_buf.clear();
        draw_bits = nullptr; block_prefix = nullptr; dtd_ai = nullptr; dtd_hu = nullptr;
        low_ram_ = false; total_entries = 0; num_draw = 0;
    }

    bool parse_header(const u8* hdr, u64 bytes) {
        if (bytes < 32 || std::memcmp(hdr, "MCDTD1\0\0", 8) != 0) return false;
        u32 mm = 0;
        std::memcpy(&mm, hdr + 8, 4);
        std::memcpy(&total_entries, hdr + 16, 8);
        std::memcpy(&num_draw, hdr + 24, 8);
        max_men = static_cast<int>(mm);
        u64 nwords = (total_entries + 63) / 64;
        off_bits_ = 32;
        off_pref_ = off_bits_ + nwords * 8;
        off_ai_   = off_pref_ + (nwords + 1) * 4;
        off_hu_   = off_ai_ + num_draw;
        return (off_hu_ + num_draw <= bytes);
    }

    bool bind_buffer(const u8* b, u64 bytes) {
        if (!parse_header(b, bytes)) return false;
        draw_bits    = reinterpret_cast<const u64*>(b + off_bits_);
        block_prefix = reinterpret_cast<const u32*>(b + off_pref_);
        dtd_ai       = b + off_ai_;
        dtd_hu       = b + off_hu_;
        return true;
    }

    bool load_mmap(const std::string& path) {
        close();
#ifdef _WIN32
        HANDLE hf = CreateFileA(path.c_str(), GENERIC_READ, FILE_SHARE_READ, nullptr,
                                OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
        if (hf == INVALID_HANDLE_VALUE) return false;
        LARGE_INTEGER fsz{};
        if (!GetFileSizeEx(hf, &fsz) || fsz.QuadPart < 32) { CloseHandle(hf); return false; }
        HANDLE hm = CreateFileMappingA(hf, nullptr, PAGE_READONLY, 0, 0, nullptr);
        if (!hm) { CloseHandle(hf); return false; }
        const void* base = MapViewOfFile(hm, FILE_MAP_READ, 0, 0, 0);
        if (!base) { CloseHandle(hm); CloseHandle(hf); return false; }
        if (!bind_buffer(static_cast<const u8*>(base), static_cast<u64>(fsz.QuadPart))) {
            UnmapViewOfFile(base); CloseHandle(hm); CloseHandle(hf); return false;
        }
        mmap_file_ = hf; mmap_handle_ = hm; mmap_base_ = base;
        return true;
#else
        int fd = ::open(path.c_str(), O_RDONLY);
        if (fd < 0) return false;
        struct stat st{};
        if (::fstat(fd, &st) != 0 || st.st_size < 32) { ::close(fd); return false; }
        void* base = ::mmap(nullptr, static_cast<size_t>(st.st_size), PROT_READ, MAP_PRIVATE, fd, 0);
        if (base == MAP_FAILED) { ::close(fd); return false; }
        if (!bind_buffer(static_cast<const u8*>(base), static_cast<u64>(st.st_size))) {
            ::munmap(base, static_cast<size_t>(st.st_size)); ::close(fd); return false;
        }
        mmap_fd_ = fd; mmap_base_ = base; mmap_len_ = static_cast<size_t>(st.st_size);
        return true;
#endif
    }

    bool load_low_ram(const std::string& path) {
        close();
        u8 hdr[32]{};
        u64 file_sz = 0;
#ifdef _WIN32
        HANDLE hf = CreateFileA(path.c_str(), GENERIC_READ, FILE_SHARE_READ, nullptr,
                                OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL | FILE_FLAG_RANDOM_ACCESS, nullptr);
        if (hf == INVALID_HANDLE_VALUE) return false;
        LARGE_INTEGER fsz{}; DWORD got = 0;
        if (!GetFileSizeEx(hf, &fsz) || fsz.QuadPart < 32 || !ReadFile(hf, hdr, 32, &got, nullptr) || got != 32) {
            CloseHandle(hf); return false;
        }
        file_sz = static_cast<u64>(fsz.QuadPart);
#else
        int fd = ::open(path.c_str(), O_RDONLY);
        if (fd < 0) return false;
        struct stat st{};
        if (::fstat(fd, &st) != 0 || st.st_size < 32 || ::pread(fd, hdr, 32, 0) != 32) {
            ::close(fd); return false;
        }
        file_sz = static_cast<u64>(st.st_size);
#endif
        if (!parse_header(hdr, file_sz)) {
#ifdef _WIN32
            CloseHandle(hf);
#else
            ::close(fd);
#endif
            return false;
        }
#ifdef _WIN32
        mmap_file_ = hf;
#else
        mmap_fd_ = fd;
#endif
        low_ram_ = true;
        return true;
    }

    inline bool read_bytes(u64 off, void* dst, size_t n) const {
#ifdef _WIN32
        OVERLAPPED ov{};
        ov.Offset = static_cast<DWORD>(off & 0xFFFFFFFFULL);
        ov.OffsetHigh = static_cast<DWORD>(off >> 32);
        DWORD got = 0;
        return ReadFile(mmap_file_, dst, static_cast<DWORD>(n), &got, &ov) && got == n;
#else
        return ::pread(mmap_fd_, dst, n, static_cast<off_t>(off)) == static_cast<ssize_t>(n);
#endif
    }

    inline bool probe(const Tablebase& tb, const Pos& p, u8& out_ai, u8& out_hu) const {
        if (!loaded()) return false;
        u16 sid; u64 idx;
        if (!tb.encode(p, sid, idx)) return false;
        u64 g = tb.slices[sid].offset + idx;
        if (g >= total_entries || tb.read_entry(g) != TB_DRAW) return false;
        size_t w = static_cast<size_t>(g >> 6);
        unsigned bit = static_cast<unsigned>(g & 63u);
        u64 mask = (bit == 0) ? 0ULL : ((u64{1} << bit) - 1ULL);
        if (!low_ram_) {
            u32 r = block_prefix[w] + static_cast<u32>(std::popcount(draw_bits[w] & mask));
            out_ai = dtd_ai[r];
            out_hu = dtd_hu[r];
            return true;
        }
        u64 bits = 0; u32 pref = 0;
        if (!read_bytes(off_bits_ + w * 8, &bits, 8)) return false;
        if (!read_bytes(off_pref_ + w * 4, &pref, 4)) return false;
        u32 r = pref + static_cast<u32>(std::popcount(bits & mask));
        if (!read_bytes(off_ai_ + r, &out_ai, 1)) return false;
        if (!read_bytes(off_hu_ + r, &out_hu, 1)) return false;
        return true;
    }
};

} // namespace mc
