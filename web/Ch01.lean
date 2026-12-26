import Mathlib

-- Group Theory: Turn It, Undo It, Count It
-- Everything through the end of Chapter 1
open Nat

#eval 8 ! * 3 ^ 8 * 12 ! * 2 ^ 12

-- continued: paste below the block above
theorem count_all : 8 ! * 3 ^ 8 * 12 ! * 2 ^ 12
    = 12 * 43252003274489856000 := by
  decide +kernel

