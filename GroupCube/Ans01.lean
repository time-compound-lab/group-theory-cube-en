import GroupCube.Ch01

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 1: solutions to the exercises
open Nat
open Ch01

namespace Ans3
-- Exercise 1.3, answer
theorem small_puzzle : 2 ! * 3 ^ 2 = 18 := by
  decide +kernel
end Ans3
