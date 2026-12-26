"""The proof of Chapter 12 as a solver. Label (0, 0, 1) always works."""
from cube import Cube, SOLVED, inverse, label, moves, mul, sign

CORE_C = "R U' L' U R' U' L U"
CORE_E = "R L' U2 R' L F2"
X_T = "R' D R F D F'"
X_F = "F U D' L2 U2 D2 R"
CAR_C = ["", "", "U2", "U'", "U2 F'", "U2 F2", "U' L", "B U'"]
CAR_E = ["", "", "L2 D", "F2 U", "U L F'", "U2 R' F'", "B' L2 D",
         "L2 D B", "U' R B", "U2 L' R' F'", "L2 B2 D", "L2 D B2"]
CAR_T = ["", "U'", "U2 B'", "U L2 B2", "R", "U' F2", "D2 R", "D' R"]
CAR_F = ["", "U'", "B' R'", "", "R", "U' F", "L U'", "R'",
         "U' F2", "D2 R2", "D' R2", "R2"]


def undo(word):
    """Run a sequence backward."""
    flip = {"": "'", "'": "", "2": "2"}
    return " ".join(w[0] + flip[w[1:]]
                    for w in reversed(word.split()))


CORE_T = f"{X_T} U {undo(X_T)} U'"
CORE_F = f"{X_F} U {undo(X_F)} U'"


def carry(car, core):
    return f"{car} {core} {undo(car)}".strip()


CYCLE_C = [carry(c, CORE_C) for c in CAR_C]  # corners 0 1 x
CYCLE_E = [carry(c, CORE_E) for c in CAR_E]  # edges 0 1 x
TWIST = [carry(c, CORE_T) for c in CAR_T]    # corner x: +1, 0: -1
FLIP = [carry(c, CORE_F) for c in CAR_F]     # flip edges x and 0


def stars(p):
    """Write a permutation as a product of swaps (0 x)."""
    p, out = list(p), []
    while p != sorted(p):
        x = p.index(0) or next(i for i, v in enumerate(p)
                               if v != i)
        out.append(x)                 # multiply by (0 x) on the left
        p = [x if v == 0 else 0 if v == x else v for v in p]
    return out


def solve(s):
    """A sequence that solves s, or None if there is none."""
    if label(s) != (0, 0, 1):
        return None
    word = []

    def do(w):
        nonlocal s
        word.extend(w.split())
        s = mul(s, moves(w))

    if sign(s.cp) == -1:
        do("U")
    for part, cycle in (("cp", CYCLE_C), ("ep", CYCLE_E)):
        t = stars(getattr(inverse(s), part))
        for x, y in zip(t[::2], t[1::2]):     # (0 x)(0 y)
            if x != 1:
                do(cycle[x])
            if y != 1:
                do(undo(cycle[y]))
    for x in range(1, 8):
        for _ in range(-s.co[x] % 3):
            do(TWIST[x])
    for x in range(1, 12):
        if s.eo[x]:
            do(FLIP[x])
    assert s == SOLVED
    return tidy(word)


def tidy(word):
    """Merge neighboring turns of the same face."""
    turns = {"": 1, "2": 2, "'": 3}
    out = []
    for w in word:
        f, n = w[0], turns[w[1:]]
        if out and out[-1][0] == f:
            n = (n + out.pop()[1]) % 4
        if n:
            out.append((f, n))
    return " ".join(f + ["", "", "2", "'"][n] for f, n in out)


if __name__ == "__main__":
    from experiment import reassemble
    total = solved = 0
    size = []
    for _ in range(12000):
        s = reassemble()
        w = solve(s)
        total += 1
        if w is not None:
            assert mul(s, moves(w)) == SOLVED
            solved += 1
            size.append(len(w.split()))
    print("Solved", solved, "of", total)
    print("Moves:", min(size), "to", max(size),
          "- average", round(sum(size) / len(size)))
