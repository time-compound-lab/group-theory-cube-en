import GroupCube.Ch02

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 2: solutions to the exercises
open Equiv
open Ch02

namespace Ans3
-- Exercise 2.3, answer
theorem back_cycle :
    (c[0, 1, 2] : Perm (Fin 4))⁻¹ = c[0, 2, 1] := by
  decide
end Ans3
