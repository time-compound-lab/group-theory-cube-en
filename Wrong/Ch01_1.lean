import GroupCube.Ch01

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 1: wrong on purpose (an error is expected)
open Nat
open Ch01

-- wrong on purpose
example : 8 ! * 3 ^ 8 * 12 ! * 2 ^ 12
    = 10 * 43252003274489856000 := by
  decide +kernel
