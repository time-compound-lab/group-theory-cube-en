import GroupCube.Ch11

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 11: solutions to the exercises
open Equiv Move

namespace Ans4
-- Exercise 11.4, answer
theorem twist_five :
    run [U', F2, R', D, R, F, D, F', U,
      F, D', F', R', D', R, U', F2, U] =
      ⟨1, Pi.single 5 1 - Pi.single 0 1, 1, 0⟩ := by
  decide +kernel
end Ans4
