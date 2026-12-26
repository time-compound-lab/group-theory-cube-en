import GroupCube.Ch06

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 6: solutions to the exercises
open Equiv Move

namespace Ans4
-- Exercise 6.4, answer
theorem no_order_17 (s : Cube) : orderOf s ≠ 17 := by
  intro h
  have hd : orderOf s ∣ Nat.card Cube :=
    orderOf_dvd_natCard s
  rw [h, card_cube] at hd
  revert hd
  decide +kernel
end Ans4
