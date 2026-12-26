"""Chapter 14 experiment: put mistakes in the table for R on purpose.

Run "lake exe cache get" first. Then, in this folder:
    python3 wrong_table.py
It copies web/Ch13.lean (all the blocks of the book joined together),
changes only the table, runs Lean, and lists the theorems that fail.
The original file is not changed. Lean runs 4 times, and each run
takes from about ten seconds to a minute.
"""
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TWIST, EDGE = "![2, 0, 0, 1, 1, 0, 0, 2]", "c[3, 4, 11, 7]"
WRONG = {
    "1s and 2s exchanged in the twists of R":
        (TWIST, "![1, 0, 0, 2, 2, 0, 0, 1]"),
    "wrong order in the edge loop of R":
        (EDGE, "c[3, 4, 7, 11]"),
    "one wrong twist in R":
        (TWIST, "![2, 0, 0, 1, 1, 0, 0, 1]"),
}
DECL = re.compile(r"(?:@\[[^\]]*\]\s*)?(?:noncomputable )?"
                  r"(?:theorem|def|abbrev|structure|inductive|instance)"
                  r"\s+([A-Za-z_][\w.']*)")


def failed(src):
    """Run Lean on src and return the names that have errors."""
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "Try.lean")
        with open(path, "w", encoding="utf-8") as f:
            f.write(src)
        r = subprocess.run(["lake", "env", "lean", path], cwd=HERE,
                           capture_output=True, text=True,
                           encoding="utf-8")
    lines, out = src.split("\n"), []
    for n in re.findall(r"Try\.lean:(\d+):\d+: error", r.stdout):
        k = int(n) - 1
        while k > 0 and not DECL.match(lines[k]):
            k -= 1
        m = DECL.match(lines[k])
        name = m.group(1) if m else lines[int(n) - 1]
        if name not in out:
            out.append(name)
    if r.returncode and not out:
        sys.exit("Lean did not run:\n" + r.stdout + r.stderr)
    return out


if __name__ == "__main__":
    with open(os.path.join(HERE, "web", "Ch13.lean"),
              encoding="utf-8") as f:
        book = f.read()
    bad = failed(book)
    print("Correct table:", ", ".join(bad) or "everything passes",
          flush=True)
    for title, (a, b) in WRONG.items():
        assert book.count(a) == 1, title
        print(title + ":")
        print("  " + ", ".join(failed(book.replace(a, b))), flush=True)
