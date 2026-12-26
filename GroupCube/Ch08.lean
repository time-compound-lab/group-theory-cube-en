import GroupCube.Ch07

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 8
open Equiv Move

-- continued: paste below swap_not_H
def twists (s : Cube) : ZMod 3 := ∑ i, s.co i
def flips (s : Cube) : ZMod 2 := ∑ i, s.eo i

theorem twists_mul (s m : Cube) :
    twists (s * m) = twists s + twists m := by
  calc twists (s * m)
      = ∑ i, (s.co (m.cp i) + m.co i) := rfl
    _ = ∑ i, s.co (m.cp i) + ∑ i, m.co i :=
        Finset.sum_add_distrib
    _ = ∑ i, s.co i + ∑ i, m.co i := by
        rw [Equiv.sum_comp m.cp s.co]

-- continued: paste below twists_mul
theorem flips_mul (s m : Cube) :
    flips (s * m) = flips s + flips m := by
  calc flips (s * m)
      = ∑ i, (s.eo (m.ep i) + m.eo i) := rfl
    _ = ∑ i, s.eo (m.ep i) + ∑ i, m.eo i :=
        Finset.sum_add_distrib
    _ = ∑ i, s.eo i + ∑ i, m.eo i := by
        rw [Equiv.sum_comp m.ep s.eo]

-- continued: paste below flips_mul
theorem twists_H (s : Cube) (h : s ∈ H) :
    twists s = 0 := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      <;> decide +kernel
  | one => decide +kernel
  | mul x y _ _ hx hy => -- ①
    rw [twists_mul, hx, hy, add_zero]
  | inv x _ hx =>
    have h0 : twists (x⁻¹ * x) = 0 := by
      rw [inv_mul_cancel]; decide +kernel
    rwa [twists_mul, hx, add_zero] at h0

-- continued: paste below twists_H
theorem flips_H (s : Cube) (h : s ∈ H) :
    flips s = 0 := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      <;> decide +kernel
  | one => decide +kernel
  | mul x y _ _ hx hy =>
    rw [flips_mul, hx, hy, add_zero]
  | inv x _ hx =>
    have h0 : flips (x⁻¹ * x) = 0 := by
      rw [inv_mul_cancel]; decide +kernel
    rwa [flips_mul, hx, add_zero] at h0

-- continued: paste below flips_H
theorem twist_pair :
    run [R', D, R, F, D, F', U,
        F, D', F', R', D', R, U']
      = ⟨1, ![1, 0, 0, 2, 0, 0, 0, 0], 1, 0⟩ := by
  decide +kernel
