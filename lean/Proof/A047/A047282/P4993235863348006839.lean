import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((1+2x+3x^2+x^3)/(1-x-x^3+x^4))` -/
theorem A047282.P4993235863348006839.correct : A047282.P4993235863348006839.Spec := by
  show ∀ n, P4993235863348006839.a n = A047282 (n + 1)
  have ha : ∀ k : ℕ, P4993235863348006839.a k =
      SequenceMachineLib.ogf [1, 2, 3, 1] [1, -1, 0, -1, 1] k := by
    intro k
    simp [P4993235863348006839.a]
  have hf : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have h1 : m / 3 * 3 ≤ m := by omega
    have h2 : m < (m / 3 + 1) * 3 := by omega
    have h1q : ((m / 3 : ℕ) : ℚ) * 3 ≤ (m : ℚ) := by exact_mod_cast h1
    have h2q : (m : ℚ) < (((m / 3 : ℕ) : ℚ) + 1) * 3 := by exact_mod_cast h2
    constructor <;> linarith
  have key : ∀ k : ℕ, A047282 (k + 1) =
      2 * ((k : ℤ) + 1) - 1 + (((k + 1) / 3 : ℕ) : ℤ) := by
    intro k
    have hf1 : ⌊((k : ℚ) + 1) / 3⌋ = (((k + 1) / 3 : ℕ) : ℤ) := by
      have h := hf (k + 1)
      simpa using h
    simp only [A047282, A047282.P12566216436458773350.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    simp [hf1]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> rw [ha, SequenceMachineLib.ogf_apply] <;>
        simp only [← ha] <;>
        simp [Finset.sum_range_succ, List.getD, ih, key] <;> norm_num [key]
    · have hL : P4993235863348006839.a n =
          P4993235863348006839.a (n - 1) + P4993235863348006839.a (n - 3) -
            P4993235863348006839.a (n - 4) := by
        simp only [P4993235863348006839.a, SequenceMachineLib.memo_apply]
        rw [SequenceMachineLib.ogf_eq_lags [1, 2, 3, 1] [1, -1, 0, -1, 1] n
          (by show 4 ≤ n; omega) (by show 5 ≤ n + 1; omega)]
        have hlen : ([1, -1, 0, -1, 1] : List ℤ).length - 1 = 4 := rfl
        rw [hlen]
        simp [Finset.sum_range_succ, List.getD] <;> ring
      rw [hL, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega),
        key n, key (n - 1), key (n - 3), key (n - 4),
        show n - 1 + 1 = n by omega, show n - 3 + 1 = n - 2 by omega,
        show n - 4 + 1 = n - 3 by omega]
      omega
