import GroupCube.Ch14

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 14: solutions to the exercises
open Equiv Move

namespace Ans3
-- Exercise 14.3, answer
theorem summary :
    H = label.ker ∧ H.index = 12 ∧
    Nat.card H = 43252003274489856000 :=
  ⟨H_eq, index_H, card_H⟩
end Ans3
