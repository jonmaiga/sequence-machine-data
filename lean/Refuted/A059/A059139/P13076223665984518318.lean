-- n = 131071
import Prog.A059.A0591
import Proof.A007.A007814
import Mathlib.Tactic

open SequenceMachineLib

private theorem valuation_pow (r k : ℕ) (hr : 2 ≤ r) : valuation (r ^ k) r = k := by
  induction k with
  | zero =>
    rw [valuation, dite_eq_right]
    rintro ⟨_, _, h⟩
    have := Nat.le_of_dvd one_pos (by simpa using h)
    omega
  | succ k ih =>
    rw [valuation, dite_eq_left ⟨hr, by positivity, dvd_pow_self r (by omega)⟩, pow_succ,
      Nat.mul_div_cancel _ (by omega), ih]

/-- The valuation of 131072 = 2^17 at 2 is 17. At 131071 the program gives 211 % (69-17) = 3, the sequence is 55. -/
theorem A059139.P13076223665984518318.incorrect : ¬ A059139.P13076223665984518318.Spec := by
  intro h
  have := h 131071
  have v : padicValNat 2 (131071 + 1) = 17 := by
    rw [show 131071 + 1 = 2 ^ 17 by norm_num]; exact padicValNat.prime_pow 17
  simp only [A059139.P13076223665984518318.a, A059139, A059139.P8007015464797935688.a, memo] at this
  rw [A007814.anchor _ (by norm_num), v, show 131071 + 1 = 2 ^ 17 by norm_num, valuation_pow 2 17 le_rfl] at this
  revert this; decide
