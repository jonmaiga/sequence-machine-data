-- n = 33554431
import Prog.A092.A0927
import Mathlib.Tactic

open SequenceMachineLib

/-- The program takes `floor(log2(n+1)) % 25`, and log2(33554432) = 25: it gives 2^0 + 33554431, the sequence is 2^25 +
33554431. -/
theorem A092754.P12140980657012308036.incorrect : ¬ A092754.P12140980657012308036.Spec := by
  intro h
  have := h 33554431
  have l : A092754.P12140980657012308036.a 33554431 = 1 + 33554431 := by
    have e : Nat.log 2 (33554431 + 1) = 25 := by
      rw [show 33554431 + 1 = 2 ^ 25 by norm_num]; exact Nat.log_pow (by norm_num) 25
    simp only [A092754.P12140980657012308036.a, memo, e]; norm_num
  have r : A092754 (33554431 + 1) = 2 ^ 25 + 33554431 := by
    have e : Real.log (((33554431 : ℕ) : ℝ) + 1) / Real.log 2 = 25 := by
      rw [show ((33554431 : ℕ) : ℝ) + 1 = 2 ^ 25 by norm_num, Real.log_pow]
      have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp; norm_num
    simp only [A092754, A092754.P1649405258800468850.a, memo, Nat.add_sub_cancel, e, roundAway]
    norm_num
  rw [l, r] at this
  norm_num at this
