import GroupCube.Ch05

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 5: solutions to the exercises
open Equiv Move

namespace Ans4
-- Exercise 5.4, answer
theorem superflip_mem :
    run [U, R2, F, B, R, B2, R, U2, L, B2, R, U', D',
      R2, F, R', L, B2, U2, F2] ∈ H :=
  run_mem _
end Ans4
