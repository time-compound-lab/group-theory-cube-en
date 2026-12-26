import GroupCube.Ch08

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 8: solutions to the exercises
open Equiv Move

namespace Ans4
-- Exercise 8.4, answer
theorem flips_turn (s : Cube) :
    flips (s * faceF) = flips s := by
  have h : flips faceF = 0 := by decide +kernel
  rw [flips_mul, h, add_zero]
end Ans4
