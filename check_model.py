"""Check that the face tables in cube.py match a real cube.

The 54 stickers are points in space, each with a position and a
direction it faces. Turning a face really rotates the stickers in
that layer by 90 degrees, clockwise as seen from outside. The result
is compared with the tables, sticker by sticker. The rotation never
uses the tables, so a mistake in them would show up here.

Usage: python3 check_model.py
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cube import CORNERS, EDGES, FACE, SOLVED, mul

AXIS = {"U": (0, 0, 1), "D": (0, 0, -1), "F": (0, -1, 0),
        "B": (0, 1, 0), "R": (1, 0, 0), "L": (-1, 0, 0)}
NAME = {v: k for k, v in AXIS.items()}


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def spin(face, v):
    """Where v goes when face turns 90 degrees clockwise."""
    n, k = AXIS[face], dot(AXIS[face], v)
    w = cross(v, n)          # the part perpendicular to n
    return tuple(k * a + b for a, b in zip(n, w))


def place(name):
    return tuple(map(sum, zip(*(AXIS[c] for c in name))))


def solid():
    """{(position, direction): letter of the home face}"""
    return {(place(n), AXIS[f]): f for n in CORNERS + EDGES for f in n}


def turn(state, face):
    return {(spin(face, p), spin(face, d)) if dot(p, AXIS[face]) == 1
            else (p, d): c for (p, d), c in state.items()}


def clockwise(name):
    """The three faces of a corner, clockwise from U or D."""
    a, b, c = name
    out = place(name)
    # if a -> b is clockwise from outside, a x b points inward
    return name if dot(cross(AXIS[a], AXIS[b]), out) < 0 else a + c + b


def from_table(s):
    """Turn a state (four tables) into stickers."""
    out = {}
    for i, n in enumerate(CORNERS):
        seat, piece = clockwise(n), clockwise(CORNERS[s.cp[i]])
        for k in range(3):
            out[place(n), AXIS[seat[(k + s.co[i]) % 3]]] = piece[k]
    for i, n in enumerate(EDGES):
        piece = EDGES[s.ep[i]]
        for k in range(2):
            out[place(n), AXIS[n[(k + s.eo[i]) % 2]]] = piece[k]
    return out


def main():
    random.seed(1)
    table, real = SOLVED, solid()
    assert from_table(table) == real
    for f in "UDLRFB":
        assert from_table(FACE[f]) == turn(solid(), f), f
    for n in range(300):
        f = random.choice("UDLRFB")
        table, real = mul(table, FACE[f]), turn(real, f)
        assert from_table(table) == real, (n, f)
    print("All six face tables and 300 random moves match the real "
          "rotation, sticker for sticker.")


if __name__ == "__main__":
    main()
