import GroupCube.Ch09

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 9: solutions to the exercises
open Equiv Move

namespace Ans4
-- Exercise 9.4, answer
theorem inj_of_ker {G L : Type*} [Group G] [Group L]
    (f : G →* L) (h : ∀ g, f g = 1 → g = 1)
    (s r : G) (e : f s = f r) : s = r := by
  have h2 : f (s⁻¹ * r) = 1 := by
    rw [map_mul, map_inv, inv_mul_eq_one, e]
  exact inv_mul_eq_one.1 (h _ h2)
end Ans4
