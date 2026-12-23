import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(7*n-n%6)/6` -/
theorem A047368.P7594607240686368773.correct : A047368.P7594607240686368773.Spec := by
  intro n
  have h_nat : 6 * (n / 6) + n % 6 = n := by omega
  have hr : n % 6 < 6 := Nat.mod_lt n (by norm_num)
  have hq : (n : ℚ) = 6 * ((n / 6 : ℕ) : ℚ) + ((n % 6 : ℕ) : ℚ) := by
    exact_mod_cast h_nat.symm
  have hr_q : ((n % 6 : ℕ) : ℚ) < 6 := by exact_mod_cast hr
  have hr_q0 : (0 : ℚ) ≤ ((n % 6 : ℕ) : ℚ) := by positivity
  have h_floor : ⌊(7 * (n : ℚ)) / 6⌋ = 7 * ((n / 6 : ℕ) : ℤ) + ((n % 6 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    constructor <;> linarith [hq, hr_q, hr_q0]
  simp only [P7594607240686368773.a, A047368.P644137771034393929.a, A047368, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [h_floor]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  linear_combination (7 / 6 : ℚ) * hq
