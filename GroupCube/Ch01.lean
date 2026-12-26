import Mathlib
open Nat

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 1
namespace Ch01

#eval 8 ! * 3 ^ 8 * 12 ! * 2 ^ 12

-- continued: paste below the block above
theorem count_all : 8 ! * 3 ^ 8 * 12 ! * 2 ^ 12
    = 12 * 43252003274489856000 := by
  decide +kernel

end Ch01
