import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(7*gcd(n, n)/5)` -/
theorem A047299.P3580659005263425416.correct : A047299.P3580659005263425416.Spec := by
  intro n
  have hgcd : Nat.gcd n n = n := by simp
  have hcancel : n + 1 - 1 = n := by omega
  have hdivmod : 5 * (7 * n / 5) + 7 * n % 5 = 7 * n := by omega
  have hdivmodQ : (5 : ℚ) * (((7 * n / 5 : ℕ) : ℚ)) + (((7 * n % 5 : ℕ) : ℚ)) = 7 * (n : ℚ) := by exact_mod_cast hdivmod
  have hrlt : 7 * n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  set q := 7 * n / 5 with hq_def
  set r := 7 * n % 5 with hr_def
  simp only [P3580659005263425416.a, A047299, P833141866872838248.a, SequenceMachineLib.memo_apply, hgcd, hcancel]
  unfold SequenceMachineLib.roundAway
  rw [if_pos (by positivity)]
  by_cases hcase : 3 ≤ r
  · have hr1 : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hcase
    have hr2 : (r : ℚ) < 5 := by exact_mod_cast hrlt
    refine Eq.trans (b := (q : ℤ) + 1) ?_ ?_
    · rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · symm
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
  · have hrle_nat : r ≤ 2 := by omega
    have hr1 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    have hr2 : (r : ℚ) ≤ 2 := by exact_mod_cast hrle_nat
    refine Eq.trans (b := (q : ℤ)) ?_ ?_
    · rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · symm
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
