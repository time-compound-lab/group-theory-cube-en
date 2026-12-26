import GroupCube.Ch12

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 13
open Equiv Move

-- continued: paste below culprit
theorem index_H : H.index = 12 := by
  rw [H_eq, index_ker]

theorem card_H :
    Nat.card H = 43252003274489856000 := by
  have h := lagrange H -- ①
  rw [index_H, card_cube] at h
  omega

theorem chance :
    (Nat.card H : ℚ) / Nat.card Cube = 1 / 12 := by
  rw [card_H, card_cube]
  norm_num

-- continued: paste below chance
theorem sixteen_short :
    1 + ∑ i ∈ Finset.range 16, 18 * 15 ^ i
      < 43252003274489856000 := by
  decide +kernel
