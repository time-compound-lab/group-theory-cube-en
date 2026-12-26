import GroupCube.Ch13

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 13: solutions to the exercises
open Equiv Move

namespace Ans4
-- Exercise 13.4, answer
theorem no_subgroup_13 (K : Subgroup H) :
    Nat.card K ≠ 13 := by
  intro h
  have hd := K.card_subgroup_dvd_card
  rw [h, card_H] at hd
  revert hd
  decide +kernel
end Ans4
