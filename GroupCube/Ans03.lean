import GroupCube.Ch03

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 3: solutions to the exercises
open Equiv Move

namespace Ans3
-- Exercise 3.3, answer
theorem cancel_left {G : Type*} [Group G] (a x y : G)
    (h : a * x = a * y) : x = y := by
  calc x = a⁻¹ * (a * x) :=
        (inv_mul_cancel_left a x).symm
    _ = a⁻¹ * (a * y) := by rw [h]
    _ = y := inv_mul_cancel_left a y
end Ans3
