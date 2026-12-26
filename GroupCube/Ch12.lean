import GroupCube.Ch11

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 12
open Equiv Move

-- continued: paste below flipAll_mem
def Good {n : ℕ} [NeZero n]
    (K : Subgroup (Perm (Fin n)))
    (p : Perm (Fin n)) : Prop :=
  (Perm.sign p = 1 → p ∈ K) ∧
  (Perm.sign p = -1 → p * swap 0 1 ∈ K)

-- continued: paste below Good
theorem good_star {n : ℕ} [NeZero n]
    (K : Subgroup (Perm (Fin n)))
    (h : ∀ x, x ≠ 0 → swap 0 x * swap 0 1 ∈ K)
    (p : Perm (Fin n)) (x : Fin n) (hx : x ≠ 0)
    (hp : Good K p) : Good K (p * swap 0 x) := by
  have e : Perm.sign (p * swap 0 x) =
      -Perm.sign p := by
    rw [map_mul, Perm.sign_swap hx.symm, mul_neg_one]
  constructor
  · intro hs
    have h1 := hp.2 (by rw [← hs, e, neg_neg])
    have h2 := mul_mem h1 (inv_mem (h x hx)) -- ①
    simpa [mul_assoc] using h2
  · intro hs
    have h1 := hp.1 (by rw [← neg_inj, ← e, hs])
    rw [mul_assoc]
    exact mul_mem h1 (h x hx)

-- continued: paste below good_star
theorem swap_star {n : ℕ} [NeZero n] (x y : Fin n)
    (hy : y ≠ 0) (h : x ≠ y) :
    swap x y = swap 0 x * swap 0 y * swap 0 x := by
  rw [swap_comm 0 y, swap_mul_swap_mul_swap hy h.symm]

theorem good_all {n : ℕ} [NeZero n]
    (K : Subgroup (Perm (Fin n)))
    (h : ∀ x, x ≠ 0 → swap 0 x * swap 0 1 ∈ K)
    (p : Perm (Fin n)) : Good K p := by
  induction p using Perm.swap_induction_on' with
  | one => exact ⟨fun _ => one_mem K, by simp⟩
  | mul_swap f x y hxy ih =>
    have star := good_star K h
    by_cases hx : x = 0
    · rw [hx]
      exact star f y (by rwa [← hx, ne_comm]) ih
    by_cases hy : y = 0
    · rw [hy, swap_comm]; exact star f x hx ih
    rw [swap_star x y hy hxy,
      ← mul_assoc, ← mul_assoc]
    exact star _ x hx (star _ y hy (star f x hx ih))

-- continued: paste below good_all
theorem vec_all {n m : ℕ} [NeZero n] [NeZero m]
    (P : (Fin n → ZMod m) → Prop) (h0 : P 0)
    (add : ∀ a b, P a → P b → P (a + b))
    (h : ∀ x, x ≠ 0 →
      P (Pi.single x 1 - Pi.single 0 1))
    (v : Fin n → ZMod m) (hv : ∑ i, v i = 0) :
    P v := by
  let d (x : Fin n) : Fin n → ZMod m :=
    Pi.single x 1 - Pi.single 0 1
  have e : v = ∑ x, (v x).val • d x := by
    ext i
    have c : ∀ x,
        ((v x).val • d x) i = v x * d x i := by
      intro x
      rw [Pi.smul_apply, nsmul_eq_mul,
        ZMod.natCast_zmod_val]
    simp only [Finset.sum_apply, c, d, Pi.sub_apply,
      mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    rw [hv] -- ①
    simp [Pi.single_apply]
  rw [e]
  refine Finset.sum_induction _ P add h0 fun x _ => ?_
  induction (v x).val with
  | zero => rwa [zero_nsmul]
  | succ k ih =>
    rw [succ_nsmul]
    refine add _ _ ih ?_
    by_cases hx : x = 0
    · simpa [d, hx] using h0
    · exact h x hx

-- continued: paste below vec_all
theorem coreT_mem : coreT ∈ H :=
  mul_mem (mul_mem (mul_mem (run_mem _) (run_mem _))
    (inv_mem (run_mem _))) (run_mem _)
theorem coreF_mem : coreF ∈ H :=
  mul_mem (mul_mem (mul_mem (run_mem _) (run_mem _))
    (inv_mem (run_mem _))) (run_mem _)

theorem corner_vec (v : Fin 8 → ZMod 3)
    (hv : ∑ i, v i = 0) :
    (⟨1, v, 1, 0⟩ : Cube) ∈ H := by
  refine vec_all (fun v => (⟨1, v, 1, 0⟩ : Cube) ∈ H)
    (one_mem H) (fun a b ha hb => ?_)
    (fun x hx => ?_) v hv
  · have e : (⟨1, a + b, 1, 0⟩ : Cube) =
        ⟨1, a, 1, 0⟩ * ⟨1, b, 1, 0⟩ := by ext <;> simp
    rw [e]; exact mul_mem ha hb
  · rw [← carT_spec x hx]
    exact carry_mem _ coreT_mem

-- continued: paste below corner_vec
theorem edge_vec (v : Fin 12 → ZMod 2)
    (hv : ∑ i, v i = 0) :
    (⟨1, 0, 1, v⟩ : Cube) ∈ H := by
  refine vec_all (fun v => (⟨1, 0, 1, v⟩ : Cube) ∈ H)
    (one_mem H) (fun a b ha hb => ?_)
    (fun x hx => ?_) v hv
  · have e : (⟨1, 0, 1, a + b⟩ : Cube) =
        ⟨1, 0, 1, a⟩ * ⟨1, 0, 1, b⟩ := by ext <;> simp
    rw [e]; exact mul_mem ha hb
  · rw [← carF_spec x hx]
    exact carry_mem _ coreF_mem

-- continued: paste below edge_vec
def cornerHom : Cube →* Perm (Fin 8) where
  toFun s := s.cp
  map_one' := rfl
  map_mul' _ _ := rfl

def edgeHom : Cube →* Perm (Fin 12) where
  toFun s := s.ep
  map_one' := rfl
  map_mul' _ _ := rfl

-- continued: paste below edgeHom
theorem corner_perm (p : Perm (Fin 8))
    (hp : Perm.sign p = 1) :
    ∃ s ∈ H, s.cp = p ∧ s.ep = 1 := by
  have h : p ∈ (H ⊓ edgeHom.ker).map cornerHom := by
    refine (good_all _ (fun x h0 => ?_) p).1 hp
    by_cases h1 : x = 1
    · rw [h1, swap_mul_self]; exact one_mem _
    · obtain ⟨e1, e2⟩ := carC_spec x h0 h1
      exact ⟨_, ⟨carry_mem _ (run_mem _), e2⟩, e1⟩
  obtain ⟨s, ⟨hs, h2⟩, h1⟩ := h
  exact ⟨s, hs, h1, h2⟩

-- continued: paste below corner_perm
theorem edge_perm (p : Perm (Fin 12))
    (hp : Perm.sign p = 1) :
    ∃ s ∈ H, s.ep = p ∧ s.cp = 1 := by
  have h : p ∈ (H ⊓ cornerHom.ker).map edgeHom := by
    refine (good_all _ (fun x h0 => ?_) p).1 hp
    by_cases h1 : x = 1
    · rw [h1, swap_mul_self]; exact one_mem _
    · obtain ⟨e1, e2⟩ := carE_spec x h0 h1
      exact ⟨_, ⟨carry_mem _ (run_mem _), e2⟩, e1⟩
  obtain ⟨s, ⟨hs, h2⟩, h1⟩ := h
  exact ⟨s, hs, h1, h2⟩

-- continued: paste below edge_perm
theorem solve_even (s : Cube) (hs : s ∈ label.ker)
    (hc : Perm.sign s.cp = 1) : s ∈ H := by
  have he : Perm.sign s.ep = 1 := by
    have h := ((label_ker_iff s).1 hs).2.2
    change Perm.sign s.cp * Perm.sign s.ep = 1 at h
    rwa [hc, one_mul] at h
  obtain ⟨a, ha, a1, a2⟩ := corner_perm s.cp hc
  obtain ⟨b, hb, b1, b2⟩ := edge_perm s.ep he
  have hab : a * b ∈ H := mul_mem ha hb
  have hr : s * (a * b)⁻¹ ∈ label.ker :=
    mul_mem hs (inv_mem (H_le hab))
  generalize hd : s * (a * b)⁻¹ = r at hr
  have r1 : r.cp = 1 := by rw [← hd]; simp [a1, b2]
  have r2 : r.ep = 1 := by rw [← hd]; simp [a2, b1]
  have ⟨ht, hf, _⟩ := (label_ker_iff r).1 hr -- ①
  have h := mul_mem (corner_vec r.co ht)
    (edge_vec r.eo hf)
  have e : r = ⟨1, r.co, 1, 0⟩ * ⟨1, 0, 1, r.eo⟩ := by
    ext <;> simp [r1, r2]
  rw [← e, ← hd] at h
  have h2 := mul_mem h hab
  rwa [inv_mul_cancel_right] at h2

-- continued: paste below solve_even
theorem ker_le : label.ker ≤ H := by
  intro s hs
  rcases Int.units_eq_one_or (Perm.sign s.cp)
    with h | h
  · exact solve_even s hs h
  · have hU : faceU ∈ H := turn_mem U
    have h2 : s * faceU ∈ H :=
      solve_even _ (mul_mem hs (H_le hU)) (by
        change Perm.sign (s.cp * faceU.cp) = 1
        rw [map_mul, h]; decide +kernel)
    simpa using mul_mem h2 (inv_mem hU)

theorem H_eq : H = label.ker :=
  le_antisymm H_le ker_le

-- continued: paste below H_eq
theorem culprit (x y : Fin 8) :
    (twisted x)⁻¹ * twisted y ∈ H := by
  rw [H_eq]
  exact suspects x y
