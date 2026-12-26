import GroupCube.Ch04

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 4: solutions to the exercises
open Equiv Move

namespace Ans4
-- Exercise 4.4, answer
theorem order_comm :
    run [R, U, R', U'] ^ 6 = 1 ∧
    run [R, U, R', U'] ^ 3 ≠ 1 ∧
    run [R, U, R', U'] ^ 2 ≠ 1 := by
  decide +kernel
end Ans4
