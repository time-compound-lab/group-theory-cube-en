import Mathlib

-- Group Theory: Turn It, Undo It, Count It
-- Everything through the end of Chapter 2
open Equiv

def p : Perm (Fin 4) := c[0, 1, 2]
def q : Perm (Fin 4) := c[0, 3]

#eval p * q
#eval q * p

-- continued: paste below q
theorem mul_rule (a b : Perm (Fin 4)) (i : Fin 4) :
    (a * b) i = a (b i) := rfl

theorem p_q_differ : p * q ≠ q * p := by
  decide

-- continued: paste below p_q_differ
theorem same_seat (a : Perm (Fin 4)) (i j : Fin 4)
    (h : a i = a j) : i = j := by
  have h2 : a⁻¹ (a i) = a⁻¹ (a j) := by rw [h] -- ①
  simpa using h2

-- continued: paste below same_seat
def upC : Perm (Fin 8) := c[0, 3, 2, 1]
def downC : Perm (Fin 8) := c[4, 5, 6, 7]
def rightC : Perm (Fin 8) := c[0, 4, 7, 3]

theorem up_down : upC * downC = downC * upC := by
  decide

theorem up_right : upC * rightC ≠ rightC * upC := by
  decide

