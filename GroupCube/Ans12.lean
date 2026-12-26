import GroupCube.Ch12

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 12: solutions to the exercises
open Equiv Move

namespace Ans4
-- Exercise 12.4, answer
theorem solvable (s : Cube) (h : label s = 1) :
    ∃ w, run w = s := by
  rw [← mem_H_iff, H_eq]
  exact h
end Ans4
