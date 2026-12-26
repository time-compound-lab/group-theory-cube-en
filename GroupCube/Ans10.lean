import GroupCube.Ch10

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 10: solutions to the exercises
open Equiv Move

namespace Ans4
-- Exercise 10.4, answer
theorem comm_ud : run [U, D, U', D'] = 1 := by
  decide +kernel
end Ans4
