import GroupCube.Ch03

-- Group Theory: Turn It, Undo It, Count It
-- Chapter 4
open Equiv Move

-- try it
#check @orderOf_dvd_iff_pow_eq_one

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
