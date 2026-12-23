import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(2*n-(n%4)%3-floor(n/4))` -/
theorem A047279.P8755539428891431163.correct : A047279.P8755539428891431163.Spec := by
  intro n
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 4⌋ = ((k / 4 : ℕ) : ℤ) := by
    intro k
    have hdm : k / 4 * 4 + k % 4 = k := by omega
    have hmod : k % 4 < 4 := by omega
    rw [Int.floor_eq_iff]
    have hdq : ((k / 4 : ℕ) : ℚ) * 4 + ((k % 4 : ℕ) : ℚ) = (k : ℚ) := by
      exact_mod_cast hdm
    have hmq : ((k % 4 : ℕ) : ℚ) < 4 := by exact_mod_cast hmod
    have hmodnn : (0 : ℚ) ≤ ((k % 4 : ℕ) : ℚ) := by positivity
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hb : ∀ k : ℕ, |(2 * k : ℤ) - ((k % 4 % 3 : ℕ) : ℤ) - ⌊(k : ℚ) / 4⌋|
      = (2 * (k : ℤ)) - ((k % 4 % 3 : ℕ) : ℤ) - ((k / 4 : ℕ) : ℤ) := by
    intro k
    rw [hfloor k]
    have hmod3 : k % 4 % 3 < 3 := by omega
    have hdivle : k / 4 ≤ k := by omega
    rw [abs_of_nonneg (by omega)]
  have hmain : ∀ m : ℕ, P18291416891113894150.a m =
      |(2 * m : ℤ) - ((m % 4 % 3 : ℕ) : ℤ) - ⌊(m : ℚ) / 4⌋| := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> norm_num [P18291416891113894150.a, SequenceMachineLib.rec_of_lt]
      · have hm5 : 5 ≤ m := by omega
        have hstep : P18291416891113894150.a m =
            P18291416891113894150.a (m - 1) + P18291416891113894150.a (m - 4) -
              P18291416891113894150.a (m - 5) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := m) (by simp; omega)
          have h1 : m - 1 < m := by omega
          have h4 : m - 4 < m := by omega
          have h5 : m - 5 < m := by omega
          simpa [P18291416891113894150.a, h1, h4, h5] using h
        rw [hstep, ih (m - 1) (by omega), ih (m - 4) (by omega), ih (m - 5) (by omega),
          hb m, hb (m - 1), hb (m - 4), hb (m - 5)]
        omega
  have hL : P8755539428891431163.a n =
      |(2 * n : ℤ) - ((n % 4 % 3 : ℕ) : ℤ) - ⌊(n : ℚ) / 4⌋| := rfl
  have hR : A047279 (n + 1) = P18291416891113894150.a n := rfl
  rw [hL, hR]
  exact (hmain n).symm
