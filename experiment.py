"""Reassemble 120,000 cubes at random and count their labels."""
import random
from collections import Counter
from cube import Cube, label

random.seed(2026)


def reassemble():
    cp, ep = list(range(8)), list(range(12))
    random.shuffle(cp)
    random.shuffle(ep)
    co = [random.randrange(3) for _ in range(8)]
    eo = [random.randrange(2) for _ in range(12)]
    return Cube(tuple(cp), tuple(co), tuple(ep), tuple(eo))


if __name__ == "__main__":
    count = Counter(label(reassemble()) for _ in range(120000))
    for tag, n in sorted(count.items()):
        print(tag, n)
