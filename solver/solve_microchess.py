"""Orchestrates full weak-solve of 4x5 Microchess using Best-First Cyclic AO*,
exports raw un-symmetrized proof certificates, and audits every single certificate
with the completely independent Python geometry rules oracle (reference_rules.py).
"""
import concurrent.futures
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
EXE = str(ROOT / "ao_solver.exe")
CERT_DIR = ROOT / "proofs"
CERT_DIR.mkdir(exist_ok=True)

sys.path.insert(0, str(ROOT.parent / "tests"))
sys.argv = ["reference_rules", "unused"]
import reference_rules as ref  # noqa: E402
import independent_verify as iv  # noqa: E402


def board_to_str(board):
    return "/".join("".join(board[i:i + 4]) for i in range(0, 20, 4))


def rights_to_str(rights):
    s = ("w" if (rights & 1) else "") + ("b" if (rights & 2) else "")
    return s or "none"


def run_branch(label, board_s, castle_s, turn_s, claim_s, cert_path, log2=26, seconds=240, root_move=None):
    cmd = [
        EXE,
        "--board", board_s,
        "--castle", castle_s,
        "--turn", turn_s,
        "--claim", claim_s,
        "--seconds", str(seconds),
        "--log2", str(log2),
        "--progress", "0",
        "--mode", "6",
        "--damp", "0",
        "--or-mult", "1",
        "--save-proof", str(cert_path),
    ]
    if root_move:
        cmd += ["--root-move", root_move]
    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    ok = (res.returncode == 0) and ("PROVEN (holder >= draw)" in res.stdout) and ("RAW VERIFY (safety): VALID" in res.stdout)
    refuted = (res.returncode == 0) and ("REFUTED (opponent wins!)" in res.stdout)
    # Extract summary line
    summary = ""
    for line in res.stdout.splitlines():
        if "Claim" in line or "RAW VERIFY" in line or "time=" in line:
            summary += "  " + line.strip() + "\n"
    return label, ok, refuted, dt, cert_path, summary, res.stderr


def main():
    t_total = time.perf_counter()
    start = (tuple("KNBR/P.../..../...p/rbnk".replace("/", "")), 0, 3)

    # 1. Claim 1: White never loses (starting from initial position, focused on 1. c1b3 which AO* proved!)
    print("=== STEP 1: Proving & independently verifying Claim 1 (White never loses) ===", flush=True)
    white_cert = CERT_DIR / "claim1_white.txt"
    label, ok, refuted, dt, _, summary, err = run_branch(
        "Claim1(White via 1.c1b3)",
        "KNBR/P.../..../...p/rbnk", "wb", "white", "first",
        white_cert, log2=26, seconds=180, root_move="c1b3"
    )
    print(f"[{label}] ok={ok} ({dt:.1f}s)\n{summary}", flush=True)
    if not ok:
        print("White Claim 1 did not close with --root-move c1b3; stderr:", err, flush=True)
        sys.exit(1)
    iv.verify_certificate(white_cert)

    # 2. Claim 2: Black never loses against EVERY legal White first move (run 3 branches in parallel!)
    moves = ref.legal(start)
    print(f"\n=== STEP 2: Proving Claim 2 (Black never loses) across all {len(moves)} White first moves (3 parallel workers) ===", flush=True)
    jobs = []
    for m in moves:
        mv_name = ref.notation(m)
        nxt_board, nxt_turn, nxt_rights = ref.apply(start, m)
        assert nxt_turn == 1
        safe_name = mv_name.replace(" ", "_").replace("(", "").replace(")", "")
        cert_path = CERT_DIR / f"claim2_after_{safe_name}.txt"
        jobs.append((
            f"Claim2(after 1.{mv_name})",
            board_to_str(nxt_board),
            rights_to_str(nxt_rights),
            "black",
            "first",  # Black is first-to-move in the post-move position AND Black is the Holder!
            cert_path,
        ))

    certs = [white_cert]
    all_ok = True
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        futs = [
            pool.submit(run_branch, lbl, bs, cs, ts, cl, cp, 26, 300, None)
            for (lbl, bs, cs, ts, cl, cp) in jobs
        ]
        for fut in concurrent.futures.as_completed(futs):
            lbl, ok, refuted, dt, cp, summary, err = fut.result()
            status = "PROVEN" if ok else ("REFUTED (WHITE WINS!)" if refuted else "UNRESOLVED")
            print(f"[{lbl}] {status} ({dt:.1f}s)\n{summary}", flush=True)
            if ok:
                iv.verify_certificate(cp)
                certs.append(cp)
            else:
                all_ok = False

    if all_ok:
        print("\n=== STEP 3: Final end-to-end independent Python audit of FULL 10-PIECE DRAW PROOF ===", flush=True)
        # Re-verify full union check
        start_verified = [iv.verify_certificate(c) for c in certs]
        white_ok = any(st == start and h == 0 for st, h, _ in start_verified)
        needed = {ref.apply(start, m) for m in ref.legal(start)}
        covered = {st for st, h, _ in start_verified if h == 1}
        assert white_ok and not (needed - covered)
        total_raw = sum(sz for _, _, sz in start_verified)
        print(f"ALL {len(certs)} CERTIFICATES INDEPENDENTLY VERIFIED! Total wall time: {time.perf_counter() - t_total:.1f}s, sum raw positions={total_raw}")
        print("====================================================================")
        print("4x5 MICROCHESS (KNBR/P.../..../...p/rbnk) WEAKLY SOLVED: EXACT DRAW!")
        print("====================================================================")
    else:
        print(f"\nPartial completion in {time.perf_counter() - t_total:.1f}s; {len(certs)-1}/{len(moves)} Claim-2 branches proven.", flush=True)


if __name__ == "__main__":
    main()
