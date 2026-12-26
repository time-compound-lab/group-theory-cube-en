import GroupCube.Ch08

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 9
open Equiv Move

-- continued: paste below twist_pair
abbrev Label :=
  Multiplicative (ZMod 3) ×
    Multiplicative (ZMod 2) × ℤˣ

def label : Cube →* Label where
  toFun s :=
    (.ofAdd (twists s), .ofAdd (flips s), parity s)
  map_one' := by decide +kernel
  map_mul' s m := by
    rw [twists_mul, flips_mul, map_mul]; rfl

-- try it
#eval label ⟨c[0, 2, 1] * c[4, 5] * c[6, 7],
  ![1, 0, 2, 0, 1, 2, 1, 0],
  c[1, 3, 2] * c[4, 9, 5] * c[10, 11],
  ![1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0]⟩

-- continued: paste below label
theorem label_ker_iff (s : Cube) : s ∈ label.ker ↔
    twists s = 0 ∧ flips s = 0 ∧ parity s = 1 := by
  rw [MonoidHom.mem_ker, Prod.ext_iff, Prod.ext_iff]
  rfl

theorem H_le : H ≤ label.ker := by
  intro s h
  rw [label_ker_iff]
  exact ⟨twists_H s h, flips_H s h, parity_H h⟩

-- continued: paste below H_le
theorem one_twist_notin :
    (⟨1, Pi.single 0 1, 1, 0⟩ : Cube) ∉ H := by
  intro h
  have h2 := H_le h -- ①
  rw [MonoidHom.mem_ker] at h2
  revert h2
  decide +kernel

-- continued: paste below one_twist_notin
theorem ker_conj (g n : Cube) (h : n ∈ label.ker) :
    g * n * g⁻¹ ∈ label.ker := by
  rw [MonoidHom.mem_ker] at h ⊢ -- ①
  rw [map_mul, map_mul, h, mul_one, map_inv]
  exact mul_inv_cancel _

-- continued: paste below ker_conj
theorem same_world (s r : Cube) :
    label s = label r ↔ s⁻¹ * r ∈ label.ker := by
  rw [MonoidHom.mem_ker] -- ①
  rw [map_mul, map_inv] -- ②
  exact inv_mul_eq_one.symm

-- continued: paste below same_world
def sample
    (a : ZMod 3) (b : ZMod 2) (c : ℤˣ) : Cube :=
  ⟨if c = 1 then 1 else swap 0 1,
   Pi.single 0 a,
   1, Pi.single 0 b⟩

theorem label_sample : ∀ a b c,
    label (sample a b c) =
      (.ofAdd a, .ofAdd b, c) := by
  decide +kernel

theorem label_surj : Function.Surjective label :=
  fun ⟨a, b, c⟩ =>
    ⟨sample a.toAdd b.toAdd c, label_sample _ _ _⟩

-- continued: paste below label_surj
noncomputable def worlds :
    Cube ⧸ label.ker ≃* Label :=
  QuotientGroup.quotientKerEquivOfSurjective
    label label_surj

theorem index_ker : label.ker.index = 12 := by
  rw [Subgroup.index_ker,
    MonoidHom.range_eq_top.2 label_surj,
    Subgroup.card_top, Nat.card_eq_fintype_card]
  rfl

-- continued: paste below index_ker
def twisted (x : Fin 8) : Cube :=
  ⟨1, Pi.single x 1, 1, 0⟩

theorem suspects (x y : Fin 8) :
    (twisted x)⁻¹ * twisted y ∈ label.ker := by
  rw [← same_world]
  revert x y
  decide +kernel

-- try it
#check @H_le
