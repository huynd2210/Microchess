"""Independent, slow geometry-based rules oracle. No third-party dependencies.

Unlike the C++ ray generator, enumerate every source/destination pair and test
piece displacement and intervening squares. Compare exact legal move sets and
perft totals via the public executable, including both castling directions.
"""
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

EXE = str(Path(sys.argv[1]).resolve())
EMPTY = "."


def side(p):
    return 0 if p.islower() else 1


def sign(n):
    return (n > 0) - (n < 0)


def hits(board, source, target):
    p = board[source]
    x, y = source % 4, source // 4
    dx, dy = target % 4 - x, target // 4 - y
    if source == target:
        return False
    if p.lower() == "p":
        return abs(dx) == 1 and dy == (-1 if side(p) == 0 else 1)
    if p.lower() == "n":
        return sorted((abs(dx), abs(dy))) == [1, 2]
    if p.lower() == "k":
        return max(abs(dx), abs(dy)) == 1
    if p.lower() == "r":
        shape = (dx == 0) != (dy == 0)
    elif p.lower() == "b":
        shape = abs(dx) == abs(dy)
    else:
        return False
    if not shape:
        return False
    for distance in range(1, max(abs(dx), abs(dy))):
        if board[(y + sign(dy) * distance) * 4 + x + sign(dx) * distance] != EMPTY:
            return False
    return True


def check(board, turn):
    king = board.index("k" if turn == 0 else "K")
    return any(p != EMPTY and side(p) != turn and hits(board, i, king) for i, p in enumerate(board))


def apply(state, move):
    board, turn, rights = state
    source, target, promotion, castle = move
    result = list(board)
    p = board[source]
    for c, home in ((0, 16), (1, 3)):
        if (source == home and p.lower() == "r") or (target == home and board[target].lower() == "r"):
            rights &= ~(1 << c)
    if p.lower() == "k":
        rights &= ~(1 << turn)
    result[source] = EMPTY
    result[target] = (promotion if turn == 0 else promotion.upper()) if promotion else p
    if castle:
        result[16 if turn == 0 else 3] = EMPTY
        result[(source + target) // 2] = "r" if turn == 0 else "R"
    return tuple(result), 1 - turn, rights


def legal(state):
    board, turn, rights = state
    result = []
    for source, p in enumerate(board):
        if p == EMPTY or side(p) != turn:
            continue
        for target, victim in enumerate(board):
            if victim != EMPTY and (side(victim) == turn or victim.lower() == "k"):
                continue
            if p.lower() == "p":
                step = -4 if turn == 0 else 4
                allowed = (target == source + step and victim == EMPTY) or (victim != EMPTY and hits(board, source, target))
            else:
                allowed = hits(board, source, target)
            if not allowed:
                continue
            choices = ("r", "b", "n") if p.lower() == "p" and target // 4 == (0 if turn == 0 else 4) else ("",)
            for promotion in choices:
                move = source, target, promotion, False
                if not check(apply(state, move)[0], turn):
                    result.append(move)
    if rights & (1 << turn) and not check(board, turn):
        source, step, rook = (19, -1, 16) if turn == 0 else (0, 1, 3)
        if board[source] == ("k" if turn == 0 else "K") and board[rook] == ("r" if turn == 0 else "R"):
            if board[source + step] == EMPTY and board[source + 2 * step] == EMPTY:
                transit = list(board)
                transit[source], transit[source + step] = EMPTY, board[source]
                move = source, source + 2 * step, "", True
                if not check(transit, turn) and not check(apply(state, move)[0], turn):
                    result.append(move)
    return result


def notation(move):
    source, target, promotion, castle = move
    def sq(i):
        return chr(97 + i % 4) + str(5 - i // 4)
    return sq(source) + sq(target) + promotion + (" (castle)" if castle else "")


def args(state):
    board, turn, rights = state
    return ["--board", "/".join("".join(board[i:i + 4]) for i in range(0, 20, 4)),
            "--turn", ("white", "black")[turn], "--castling", ("none", "w", "b", "wb")[rights]]


def run(*arguments, success=True):
    result = subprocess.run([EXE, *arguments], capture_output=True, text=True, timeout=60)
    if success:
        assert result.returncode == 0, result.stderr
    else:
        assert result.returncode != 0, arguments
    return result.stdout


def perft(state, depth):
    if depth == 0:
        return 1
    return sum(perft(apply(state, move), depth - 1) for move in legal(state))


def compare(state, depth=0):
    output = run(*args(state), "--moves")
    actual = {line for line in output.splitlines() if re.fullmatch(r"[a-d][1-5][a-d][1-5][rbn]?( \(castle\))?", line)}
    expected = {notation(move) for move in legal(state)}
    assert actual == expected, (state, actual - expected, expected - actual)
    if depth:
        expected_count = perft(state, depth)
        output = run(*args(state), "--perft", str(depth))
        actual_count = int(re.search(r"perft\(\d+\)=(\d+)", output)[1])
        assert expected_count == actual_count, (state, expected_count, actual_count)
        return actual_count


def main():
    start = tuple("KNBR/P.../..../...p/rbnk".replace("/", "")), 0, 3
    assert len(start[0]) == 20
    print("Independent initial perft:", [compare(start, d) for d in range(1, 5)])
    fixtures = [
        (".K../..../..../..../r..k", 0, 1),
        ("K..R/..../..../..../..k.", 1, 2),
        (".K../..R./..../..../r..k", 0, 1),
        ("..K./.R../..../..../r..k", 0, 1),
        (".K../...R/..../..../r..k", 0, 1),
        (".R.K/p.../..../..../...k", 0, 0),
        ("K..R/..../..../...r/...k", 0, 0),
    ]
    for board, turn, rights in fixtures:
        compare((tuple(board.replace("/", "")), turn, rights), 2)
    rng = random.Random(1618033)
    state = start
    for i in range(80):
        compare(state, 2 if i % 8 == 0 else 0)
        for _ in range(3):
            moves = legal(state)
            state = apply(state, rng.choice(moves)) if moves else start
        if i % 20 == 19:
            state = start
    with tempfile.TemporaryDirectory(prefix="microchess-oracle-") as temporary:
        tt = str(Path(temporary) / "resume.tt")
        first = run("--tt", tt, "--max-expansions", "1")
        assert "Result: UNKNOWN" in first and "graph_closed=no" in first
        second = run("--tt", tt, "--max-expansions", "1")
        assert "Resumed" in second and "expanded=2 " in second
        run("--tt", tt, "--turn", "black", success=False)
    for bad in (["--max-nodes", "-1"], ["--max-expansions", "18446744073709551616"],
                ["--seconds", "nan"], ["--seconds", "-1"], ["--turn", "green"],
                ["--tt"], ["--board", "bad"], ["--unknown"]):
        run(*bad, success=False)
    print("Independent rules, perft, CLI validation, and checkpoint tests passed")


if __name__ == "__main__":
    main()
