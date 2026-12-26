import GroupCube.Ch04

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 5
open Equiv Move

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
