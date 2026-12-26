import GroupCube.Ch10

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 11
open Equiv Move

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
