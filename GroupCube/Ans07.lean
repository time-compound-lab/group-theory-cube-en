import GroupCube.Ch07

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 7: solutions to the exercises
open Equiv Move

namespace Ans4
-- Exercise 7.4, answer
theorem sign_faceU :
    Perm.sign faceU.cp = -1 ∧
    Perm.sign faceU.ep = -1 := by
  decide +kernel
end Ans4
