import Mathlib

-- Group Theory: Turn It, Undo It, Count It
-- Everything through the end of Chapter 13
open Equiv

theorem eq_inv_of_mul {G : Type*} [Group G] (a x : G)
    (h : a * x = 1) : x = a⁻¹ := by
  calc x = 1 * x := (one_mul x).symm
    _ = (a⁻¹ * a) * x := by rw [inv_mul_cancel]
    _ = a⁻¹ * (a * x) := mul_assoc _ _ _
    _ = a⁻¹ * 1 := by rw [h]
    _ = a⁻¹ := mul_one _

-- continued: paste below eq_inv_of_mul
theorem socks_shoes {G : Type*} [Group G] (a b : G) :
    b⁻¹ * a⁻¹ = (a * b)⁻¹ := by
  apply eq_inv_of_mul -- ①
  rw [mul_assoc, ← mul_assoc b, mul_inv_cancel] -- ②
  rw [one_mul, mul_inv_cancel]

-- continued: paste below socks_shoes
@[ext] structure Cube where
  cp : Perm (Fin 8)
  co : Fin 8 → ZMod 3
  ep : Perm (Fin 12)
  eo : Fin 12 → ZMod 2

-- continued: paste below Cube
@[simps] instance : Mul Cube := ⟨fun s m =>
  { cp := s.cp * m.cp
    co := fun i => s.co (m.cp i) + m.co i
    ep := s.ep * m.ep
    eo := fun i => s.eo (m.ep i) + m.eo i }⟩

@[simps] instance : One Cube := ⟨⟨1, 0, 1, 0⟩⟩

@[simps] instance : Inv Cube := ⟨fun s =>
  { cp := s.cp⁻¹
    co := fun i => -s.co (s.cp⁻¹ i)
    ep := s.ep⁻¹
    eo := fun i => -s.eo (s.ep⁻¹ i) }⟩

-- continued: paste below the Inv Cube instance
instance : Group Cube where
  mul_assoc a b c := by ext <;> simp [add_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext <;> simp [CharTwo.add_self_eq_zero]

-- continued: paste below the Group Cube instance
def faceU : Cube :=
  ⟨c[0, 3, 2, 1], 0, c[0, 3, 2, 1], 0⟩
def faceD : Cube :=
  ⟨c[4, 5, 6, 7], 0, c[8, 9, 10, 11], 0⟩
def faceL : Cube := ⟨c[1, 2, 6, 5],
  ![0, 1, 2, 0, 0, 2, 1, 0], c[1, 6, 9, 5], 0⟩
def faceR : Cube := ⟨c[0, 4, 7, 3],
  ![2, 0, 0, 1, 1, 0, 0, 2], c[3, 4, 11, 7], 0⟩
def faceF : Cube := ⟨c[0, 1, 5, 4],
  ![1, 2, 0, 0, 2, 1, 0, 0], c[0, 5, 8, 4],
  ![1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0]⟩
def faceB : Cube := ⟨c[2, 3, 7, 6],
  ![0, 0, 1, 2, 0, 0, 2, 1], c[2, 7, 10, 6],
  ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0]⟩

-- continued: paste below faceB
inductive Move
  | U | U2 | U' | D | D2 | D' | L | L2 | L'
  | R | R2 | R' | F | F2 | F' | B | B2 | B'
open Move

def turn : Move → Cube
  | U => faceU | U2 => faceU ^ 2 | U' => faceU⁻¹
  | D => faceD | D2 => faceD ^ 2 | D' => faceD⁻¹
  | L => faceL | L2 => faceL ^ 2 | L' => faceL⁻¹
  | R => faceR | R2 => faceR ^ 2 | R' => faceR⁻¹
  | F => faceF | F2 => faceF ^ 2 | F' => faceF⁻¹
  | B => faceB | B2 => faceB ^ 2 | B' => faceB⁻¹

def run (w : List Move) : Cube := (w.map turn).prod

-- continued: paste below run
instance : DecidableEq Cube := fun a b =>
  decidable_of_iff (a.cp = b.cp ∧ a.co = b.co ∧
    a.ep = b.ep ∧ a.eo = b.eo) Cube.ext_iff.symm

theorem ru_ne_ur : run [R, U] ≠ run [U, R] := by
  decide +kernel

theorem undo_ruf :
    run [F', U', R'] = (run [R, U, F])⁻¹ := by
  decide +kernel

-- continued: paste below undo_ruf
theorem ru_105 : run [R, U] ^ 105 = 1 := by
  decide +kernel

theorem ru_not :
    run [R, U] ^ 35 ≠ 1 ∧ run [R, U] ^ 21 ≠ 1 ∧
    run [R, U] ^ 15 ≠ 1 := by
  decide +kernel

-- continued: paste below ru_not
theorem order_ru : orderOf (run [R, U]) = 105 := by
  have hd : orderOf (run [R, U]) ∣ 105 :=
    orderOf_dvd_of_pow_eq_one ru_105
  have h35 : ¬ orderOf (run [R, U]) ∣ 35 := fun h =>
    ru_not.1 (orderOf_dvd_iff_pow_eq_one.1 h)
  have h21 : ¬ orderOf (run [R, U]) ∣ 21 := fun h =>
    ru_not.2.1 (orderOf_dvd_iff_pow_eq_one.1 h)
  have h15 : ¬ orderOf (run [R, U]) ∣ 15 := fun h =>
    ru_not.2.2 (orderOf_dvd_iff_pow_eq_one.1 h)
  generalize orderOf (run [R, U]) = d at * -- ①
  have hm : d ∈ Nat.divisors 105 := by simp [hd]
  have hall : ∀ e ∈ Nat.divisors 105, ¬ e ∣ 35 →
      ¬ e ∣ 21 → ¬ e ∣ 15 → e = 105 := by decide
  exact hall d hm h35 h21 h15

-- continued: paste below order_ru
def H : Subgroup Cube :=
  Subgroup.closure
    {faceU, faceD, faceL, faceR, faceF, faceB}

-- continued: paste below H
theorem run_append (v w : List Move) :
    run (v ++ w) = run v * run w := by
  simp [run]

def back : Move → Move
  | U => U' | U2 => U2 | U' => U
  | D => D' | D2 => D2 | D' => D
  | L => L' | L2 => L2 | L' => L
  | R => R' | R2 => R2 | R' => R
  | F => F' | F2 => F2 | F' => F
  | B => B' | B2 => B2 | B' => B

theorem turn_back (m : Move) :
    turn (back m) = (turn m)⁻¹ := by
  cases m <;> decide +kernel

-- continued: paste below turn_back
def undo (w : List Move) : List Move :=
  (w.map back).reverse

theorem run_undo (w : List Move) :
    run (undo w) = (run w)⁻¹ := by
  simp [run, undo, List.prod_inv_reverse,
    List.map_reverse, Function.comp_def, turn_back]

-- continued: paste below run_undo
theorem turn_mem (m : Move) : turn m ∈ H := by
  have h : ∀ s ∈ ({faceU, faceD, faceL, faceR,
      faceF, faceB} : Set Cube), s ∈ H :=
    fun s hs => Subgroup.subset_closure hs
  cases m <;> first
    | exact pow_mem (h _ (by simp)) 2
    | exact inv_mem (h _ (by simp))
    | exact h _ (by simp [turn])

theorem run_mem (w : List Move) : run w ∈ H := by
  apply list_prod_mem
  intro s hs
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hs
  exact turn_mem m

-- continued: paste below run_mem
theorem mem_H_iff (s : Cube) :
    s ∈ H ↔ ∃ w, run w = s := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨[U], by simp [run, turn]⟩
      · exact ⟨[D], by simp [run, turn]⟩
      · exact ⟨[L], by simp [run, turn]⟩
      · exact ⟨[R], by simp [run, turn]⟩
      · exact ⟨[F], by simp [run, turn]⟩
      · exact ⟨[B], by simp [run, turn]⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨v, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      exact ⟨v ++ w, run_append v w⟩
    | inv x _ hx =>
      obtain ⟨w, rfl⟩ := hx
      exact ⟨undo w, run_undo w⟩
  · rintro ⟨w, rfl⟩
    exact run_mem w

-- continued: paste below mem_H_iff
theorem coset_inj {G : Type*} [Group G]
    (K : Subgroup G) (s : G) :
    Function.Injective
      (fun k : K => s * (k : G)) := by
  intro h k e -- ①
  have e2 : (h : G) = k := mul_left_cancel e
  exact Subtype.ext e2

theorem same_box {G : Type*} [Group G]
    (K : Subgroup G) (s r h k : G)
    (hh : h ∈ K) (hk : k ∈ K) (e : s * h = r * k) :
    s⁻¹ * r ∈ K := by
  have e2 : s⁻¹ * r = h * k⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e,
      mul_inv_cancel_right]
  rw [e2] -- ②
  exact K.mul_mem hh (K.inv_mem hk)

-- continued: paste below same_box
def cubeEquiv : Cube ≃
    Perm (Fin 8) × (Fin 8 → ZMod 3) ×
    Perm (Fin 12) × (Fin 12 → ZMod 2) where
  toFun s := (s.cp, s.co, s.ep, s.eo)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_cube :
    Nat.card Cube = 519024039293878272000 := by
  rw [Nat.card_congr cubeEquiv]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm,
    Nat.factorial]

instance : Finite Cube :=
  Finite.of_equiv _ cubeEquiv.symm

-- continued: paste below the Finite Cube instance
theorem lagrange (K : Subgroup Cube) :
    Nat.card K * K.index = Nat.card Cube :=
  K.card_mul_index

theorem no_order_13 (s : Cube) : orderOf s ≠ 13 := by
  intro h
  have hd : orderOf s ∣ Nat.card Cube :=
    orderOf_dvd_natCard s
  rw [h, card_cube] at hd -- ①
  revert hd
  decide +kernel

-- continued: paste below no_order_13
def parity : Cube →* ℤˣ where
  toFun s := Perm.sign s.cp * Perm.sign s.ep
  map_one' := by simp
  map_mul' s m := by
    calc Perm.sign (s.cp * m.cp) *
          Perm.sign (s.ep * m.ep)
        = (Perm.sign s.cp * Perm.sign m.cp) *
          (Perm.sign s.ep * Perm.sign m.ep) := by
          rw [map_mul, map_mul]
      _ = (Perm.sign s.cp * Perm.sign s.ep) *
          (Perm.sign m.cp * Perm.sign m.ep) :=
          mul_mul_mul_comm _ _ _ _

-- continued: paste below parity
theorem parity_H : H ≤ parity.ker := by
  rw [H, Subgroup.closure_le] -- ①
  rintro s (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (show parity _ = 1
     decide +kernel)

-- continued: paste below parity_H
theorem swap_not_H :
    (⟨1, 0, swap 0 1, 0⟩ : Cube) ∉ H := by
  intro h
  have h2 := parity_H h
  revert h2
  show ¬ parity _ = 1
  decide +kernel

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

-- continued: paste below suspects
theorem no_overlap {α : Type*} (a b : Perm α)
    (h : ∀ i, a i = i ∨ b i = i) :
    a * b * a⁻¹ * b⁻¹ = 1 := by
  have hd : a * b = b * a := Perm.Disjoint.commute h
  rw [hd, mul_inv_cancel_right, mul_inv_cancel]

-- continued: paste below no_overlap
theorem stay {α : Type*} (a b : Perm α) (x : α)
    (h : ∀ i, a i ≠ i → b i ≠ i → i = x)
    (ha : a x ≠ x) : b (a x) = a x := by
  by_contra hb -- ①
  have h2 : a (a x) ≠ a x :=
    fun e => ha (a.injective e)
  exact ha (h (a x) h2 hb)

-- continued: paste below stay
theorem one_overlap {α : Type*} (a b : Perm α) (x : α)
    (h : ∀ i, a i ≠ i → b i ≠ i → i = x)
    (ha : a x ≠ x) (hb : b x ≠ x) :
    (a * b * a⁻¹ * b⁻¹) (a x) = b x := by
  have h1 : b⁻¹ (a x) = a x := by
    rw [Perm.inv_eq_iff_eq, stay a b x h ha]
  have h2 : a (b x) = b x :=
    stay b a x (fun i p q => h i q p) hb
  calc a (b (a⁻¹ (b⁻¹ (a x))))
      = a (b (a⁻¹ (a x))) := by rw [h1]
    _ = a (b x) := by simp
    _ = b x := h2

-- continued: paste below one_overlap
def coreC : Cube :=
  run [R, U', L', U, R', U', L, U]

theorem coreC_eq : coreC =
    ⟨c[0, 2, 3], ![1, 0, 1, 1, 0, 0, 0, 0],
      1, 0⟩ := by
  decide +kernel

-- continued: paste below coreC_eq
def coreE : Cube := run [R, L', U2, R', L, F2]

theorem coreE_eq : coreE = ⟨1, 0, c[0, 8, 2], 0⟩ := by
  decide +kernel

-- continued: paste below coreE_eq
def twX : Cube := run [R', D, R, F, D, F']
def coreT : Cube :=
  twX * run [U] * twX⁻¹ * run [U']
def flY : Cube := run [F, U, D', L2, U2, D2, R]
def coreF : Cube :=
  flY * run [U] * flY⁻¹ * run [U']

theorem coreT_eq : coreT =
    ⟨1, ![1, 0, 0, 2, 0, 0, 0, 0], 1, 0⟩ := by
  decide +kernel

theorem coreF_eq : coreF =
    ⟨1, 0, 1, Pi.single 0 1 + Pi.single 3 1⟩ := by
  decide +kernel

-- continued: paste below coreF_eq
theorem conj_cycle {α : Type*}
    (g c : Perm α) (i : α) :
    (g * c * g⁻¹) (g i) = g (c i) := by
  simp

-- continued: paste below conj_cycle
def carry (w : List Move) (s : Cube) : Cube :=
  run w * s * (run w)⁻¹

theorem carry_mem (w : List Move) {s : Cube}
    (hs : s ∈ H) : carry w s ∈ H :=
  mul_mem (mul_mem (run_mem w) hs)
    (inv_mem (run_mem w))

-- continued: paste below carry_mem
def carC : Fin 8 → List Move :=
  ![[], [], [U2], [U'], [U2, F'], [U2, F2],
    [U', L], [B, U']]
def carE : Fin 12 → List Move :=
  ![[], [], [L2, D], [F2, U], [U, L, F'],
    [U2, R', F'], [B', L2, D], [L2, D, B],
    [U', R, B], [U2, L', R', F'], [L2, B2, D],
    [L2, D, B2]]
def carT : Fin 8 → List Move :=
  ![[], [U'], [U2, B'], [U, L2, B2], [R], [U', F2],
    [D2, R], [D', R]]
def carF : Fin 12 → List Move :=
  ![[], [U'], [B', R'], [], [R], [U', F], [L, U'],
    [R'], [U', F2], [D2, R2], [D', R2], [R2]]

-- continued: paste below carF
theorem carC_spec : ∀ x, x ≠ 0 → x ≠ 1 →
    (carry (carC x) coreC).cp = swap 0 x * swap 0 1 ∧
    (carry (carC x) coreC).ep = 1 := by
  decide +kernel

theorem carE_spec : ∀ x, x ≠ 0 → x ≠ 1 →
    (carry (carE x) coreE).ep = swap 0 x * swap 0 1 ∧
    (carry (carE x) coreE).cp = 1 := by
  decide +kernel

-- continued: paste below carE_spec
theorem carT_spec : ∀ x, x ≠ 0 →
    carry (carT x) coreT =
      ⟨1, Pi.single x 1 - Pi.single 0 1, 1, 0⟩ := by
  decide +kernel

theorem carF_spec : ∀ x, x ≠ 0 →
    carry (carF x) coreF =
      ⟨1, 0, 1, Pi.single x 1 - Pi.single 0 1⟩ := by
  decide +kernel

-- continued: paste below carF_spec
def flipAll : Cube := ⟨1, 0, 1, fun _ => 1⟩

theorem flipAll_comm (s : Cube) :
    flipAll * s = s * flipAll := by
  ext <;> simp [flipAll, add_comm]

theorem flipAll_eq :
    run [U, R2, F, B, R, B2, R, U2, L, B2, R, U', D',
      R2, F, R', L, B2, U2, F2] = flipAll := by
  decide +kernel

theorem flipAll_mem : flipAll ∈ H := by
  rw [← flipAll_eq]
  exact run_mem _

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

-- continued: paste below culprit
theorem index_H : H.index = 12 := by
  rw [H_eq, index_ker]

theorem card_H :
    Nat.card H = 43252003274489856000 := by
  have h := lagrange H -- ①
  rw [index_H, card_cube] at h
  omega

theorem chance :
    (Nat.card H : ℚ) / Nat.card Cube = 1 / 12 := by
  rw [card_H, card_cube]
  norm_num

-- continued: paste below chance
theorem sixteen_short :
    1 + ∑ i ∈ Finset.range 16, 18 * 15 ^ i
      < 43252003274489856000 := by
  decide +kernel

