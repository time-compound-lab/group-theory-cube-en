"""The 3x3x3 puzzle cube, written as four tables.

cp[i] : the number of the corner now in corner seat i
co[i] : its twist (0, 1, 2; a third of a turn clockwise is 1)
ep[i] : the number of the edge now in edge seat i
eo[i] : its flip (0, 1)
"""
from collections import namedtuple

Cube = namedtuple("Cube", "cp co ep eo")

CORNERS = ["UFR", "UFL", "UBL", "UBR", "DFR", "DFL", "DBL", "DBR"]
EDGES = ["UF", "UL", "UB", "UR", "FR", "FL", "BL", "BR",
         "DF", "DL", "DB", "DR"]

SOLVED = Cube(tuple(range(8)), (0,) * 8, tuple(range(12)), (0,) * 12)


def mul(s, m):
    """Do s, then m."""
    return Cube(
        tuple(s.cp[m.cp[i]] for i in range(8)),
        tuple((s.co[m.cp[i]] + m.co[i]) % 3 for i in range(8)),
        tuple(s.ep[m.ep[i]] for i in range(12)),
        tuple((s.eo[m.ep[i]] + m.eo[i]) % 2 for i in range(12)))


def inverse(s):
    cp, co, ep, eo = [0] * 8, [0] * 8, [0] * 12, [0] * 12
    for i in range(8):
        cp[s.cp[i]] = i
        co[s.cp[i]] = -s.co[i] % 3
    for i in range(12):
        ep[s.ep[i]] = i
        eo[s.ep[i]] = s.eo[i]
    return Cube(tuple(cp), tuple(co), tuple(ep), tuple(eo))


# Turn a face 90 degrees clockwise. From the left, the numbers are
# the pieces that come to seats 0, 1, 2, ...
U = Cube((3, 0, 1, 2, 4, 5, 6, 7), (0, 0, 0, 0, 0, 0, 0, 0),
         (3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11),
         (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
D = Cube((0, 1, 2, 3, 5, 6, 7, 4), (0, 0, 0, 0, 0, 0, 0, 0),
         (0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8),
         (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
L = Cube((0, 2, 6, 3, 4, 1, 5, 7), (0, 1, 2, 0, 0, 2, 1, 0),
         (0, 6, 2, 3, 4, 1, 9, 7, 8, 5, 10, 11),
         (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
R = Cube((4, 1, 2, 0, 7, 5, 6, 3), (2, 0, 0, 1, 1, 0, 0, 2),
         (0, 1, 2, 4, 11, 5, 6, 3, 8, 9, 10, 7),
         (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
F = Cube((1, 5, 2, 3, 0, 4, 6, 7), (1, 2, 0, 0, 2, 1, 0, 0),
         (5, 1, 2, 3, 0, 8, 6, 7, 4, 9, 10, 11),
         (1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0))
B = Cube((0, 1, 3, 7, 4, 5, 2, 6), (0, 0, 1, 2, 0, 0, 2, 1),
         (0, 1, 7, 3, 4, 5, 2, 10, 8, 9, 6, 11),
         (0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0))
FACE = dict(U=U, D=D, L=L, R=R, F=F, B=B)


def moves(word):
    """Turn a sequence such as "R U2 R'" into one state."""
    s = SOLVED
    for w in word.split():
        for _ in range({"": 1, "2": 2, "'": 3}[w[1:]]):
            s = mul(s, FACE[w[0]])
    return s


def order(s):
    """How many repetitions until it returns?"""
    n, t = 1, s
    while t != SOLVED:
        n, t = n + 1, mul(t, s)
    return n


def sign(p):
    """Sign of a permutation: 1 if even, -1 if odd."""
    return (-1) ** sum(p[i] > p[j] for j in range(len(p))
                       for i in range(j))


def label(s):
    """The label: total twist, total flip, parity."""
    return (sum(s.co) % 3, sum(s.eo) % 2,
            sign(s.cp) * sign(s.ep))
