"""Completely independent Python proof verifier for Microchess safety certificates.

Uses ONLY tests/reference_rules.py (slow geometry-based rules oracle) — shares ZERO
code, bitboards, or symmetry logic with the C++ AO* solver!

Usage:
  python independent_verify.py proof1.txt [proof2.txt ...]
  python independent_verify.py --check-full-draw white_claim.txt black_b1.txt ...
"""
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "reference"))
sys.argv_saved = sys.argv[:]
sys.argv = ["reference_rules", "unused"]
import reference_rules as ref  # noqa: E402
sys.argv = sys.argv_saved


def cannot_be_mated(board, holder_turn):
    # Opponent pieces (excluding king)
    opp_turn = 1 - holder_turn
    opp_nonking = [p.lower() for p in board if p != "." and ref.side(p) == opp_turn and p.lower() != "k"]
    if len(opp_nonking) == 0:
        return True
    hold_nonking = [p.lower() for p in board if p != "." and ref.side(p) == holder_turn and p.lower() != "k"]
    if len(hold_nonking) == 0 and len(opp_nonking) == 1 and opp_nonking[0] in ("n", "b"):
        return True
    return False


def parse_rights(s):
    r = 0
    if "w" in s:
        r |= 1
    if "b" in s:
        r |= 2
    return r


def verify_certificate(path):
    t0 = time.perf_counter()
    policy = {}
    with open(path, "r", encoding="utf-8") as f:
        header = f.readline().strip().split()
        assert header[0] == "SAFE", f"Expected SAFE certificate, got {header}"
        root_board = tuple(header[1].replace("/", ""))
        root_turn = 0 if header[2] == "white" else 1
        root_rights = parse_rights(header[3])
        holder_turn = 0 if header[4] == "white" else 1
        for line in f:
            line = line.strip()
            if not line:
                continue
            parts = line.split(" ", 2)
            b = tuple(parts[0].replace("/", ""))
            rights = int(parts[1])
            mv = parts[2]
            policy[(b, rights)] = mv

    root_state = (root_board, root_turn, root_rights)
    visited = {root_state}
    stack = [root_state]
    holder_nodes = 0
    opp_nodes = 0
    terminals = 0

    while stack:
        st = stack.pop()
        board, turn, rights = st
        if cannot_be_mated(board, holder_turn):
            terminals += 1
            continue
        moves = ref.legal(st)
        if not moves:
            if turn == holder_turn and ref.check(board, turn):
                raise AssertionError(f"INVALID PROOF: Holder checkmated at {st}")
            terminals += 1
            continue
        if turn == holder_turn:
            holder_nodes += 1
            key = (board, rights)
            if key not in policy:
                raise AssertionError(f"INVALID PROOF: Missing policy move for holder state {st}")
            want = policy[key]
            chosen = None
            for m in moves:
                if ref.notation(m) == want:
                    chosen = m
                    break
            if chosen is None:
                raise AssertionError(f"INVALID PROOF: Illegal policy move {want!r} at {st}")
            nxt = ref.apply(st, chosen)
            if nxt not in visited:
                visited.add(nxt)
                stack.append(nxt)
        else:
            opp_nodes += 1
            for m in moves:
                nxt = ref.apply(st, m)
                if nxt not in visited:
                    visited.add(nxt)
                    stack.append(nxt)

    dt = time.perf_counter() - t0
    print(
        f"INDEPENDENT PYTHON VERIFY PASSED: {Path(path).name} "
        f"(holder={'white' if holder_turn == 0 else 'black'}, root_turn={'white' if root_turn == 0 else 'black'}, "
        f"visited={len(visited)} [holder={holder_nodes}, opp={opp_nodes}, term={terminals}], {dt:.2f}s)"
    )
    return root_state, holder_turn, len(visited)


def main():
    args = sys.argv[1:]
    if not args:
        print("Usage: python independent_verify.py [--check-full-draw] <cert1> ...")
        sys.exit(2)
    check_full = False
    if args[0] == "--check-full-draw":
        check_full = True
        args = args[1:]

    verified = []
    for p in args:
        verified.append(verify_certificate(p))

    if check_full:
        start = (tuple("KNBR/P.../..../...p/rbnk".replace("/", "")), 0, 3)
        white_ok = any(st == start and h == 0 for st, h, _ in verified)
        assert white_ok, "Missing verified White-never-loses certificate for initial position!"
        # Check Black-never-loses either directly at start OR covering EVERY legal White first move!
        black_direct = any(st == start and h == 1 for st, h, _ in verified)
        if not black_direct:
            needed = {ref.apply(start, m) for m in ref.legal(start)}
            covered = {st for st, h, _ in verified if h == 1}
            missing = needed - covered
            assert not missing, f"Missing Black-never-loses certificates for {len(missing)} first moves!"
        print("====================================================================")
        print("FULL 4x5 MICROCHESS WEAK SOLVE VERIFIED: EXACT DRAW (100% INDEPENDENT)")
        print("====================================================================")


if __name__ == "__main__":
    main()
