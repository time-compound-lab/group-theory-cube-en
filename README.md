# Code for *Group Theory: Turn It, Undo It, Count It*

Abstract Algebra with the Puzzle Cube: Permutations, Cosets, and the First Isomorphism Theorem, Checked in Lean 4

All the code from *Group Theory: Turn It, Undo It, Count It* by Abel Faculde (Time & Compound Lab).

## Get the code

- Click the green **Code** button, then **Download ZIP**.
- Or with git: `git clone https://github.com/time-compound-lab/group-theory-cube-en.git`

## Run it

Requirements: Lean 4 (install with elan; the version, 4.34.1, is set by lean-toolchain) and Mathlib v4.34.1 (fetched by lake exe cache get below). The Python programs need only Python 3.

Example:

```
lake exe cache get
lake build
python3 check_model.py
python3 solve.py
python3 axioms.py
python3 wrong_table.py
```

## Layout

`web/Ch08.lean` holds all the Lean blocks through the end of Chapter 8 in one file. Paste it into a browser (live.lean-lang.org) and you can start from Chapter 9. `GroupCube/Ch03.lean` is one chapter (each file loads the chapter before it), `GroupCube/Ans03.lean` holds the solutions to the exercises, and `Wrong/` holds the block that is wrong on purpose (an error is the right outcome). In Python, `cube.py` multiplies states, `check_model.py` compares the tables with a real rotation, `experiment.py` is the experiment of Chapter 9, and `solve.py` is the solver of Chapter 12. `axioms.py` (which axioms were used) and `wrong_table.py` (the wrong-table experiment of Chapter 14) call Lean, so run them after `lake build`.

## License

MIT. Copy it, change it, use it.
