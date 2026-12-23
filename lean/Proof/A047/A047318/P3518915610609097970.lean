import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((x+x^2+2x^3+x^4+x^5+x^6)/(1-x-x^6+x^7))` -/
theorem A047318.P3518915610609097970.correct : A047318.P3518915610609097970.Spec := by
  show ∀ n, P3518915610609097970.a n = A047318 (n + 1)
  have ha : ∀ k : ℕ, P3518915610609097970.a k =
      SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1, 1] [1, -1, 0, 0, 0, 0, -1, 1] k := by
    intro k
    simp [P3518915610609097970.a]
  have hdiv : ∀ m : ℤ, ⌊(m : ℚ) / 6⌋ = m / 6 := by
    intro m
    have h1 : m / 6 * 6 ≤ m := by omega
    have h2 : m < (m / 6 + 1) * 6 := by omega
    rw [Int.floor_eq_iff]
    constructor
    · have hc : ((m / 6 * 6 : ℤ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
      push_cast at hc
      linarith [hc]
    · have hc : (m : ℚ) < (((m / 6 + 1) * 6 : ℤ) : ℚ) := by exact_mod_cast h2
      push_cast at hc
      linarith [hc]
  have hform : ∀ k : ℕ, A047318 (k + 1) = (k : ℤ) + 1 + ((k : ℤ) - 3) / 6 := by
    intro k
    have hd := hdiv ((k : ℤ) - 3)
    push_cast at hd
    simp [A047318, A047318.P2905461629642307148.a, hd]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 7
    · interval_cases n <;> rw [ha, SequenceMachineLib.ogf_apply] <;> simp only [← ha] <;> simp [Finset.sum_range_succ, List.getD, ih] <;> norm_num [A047318, A047318.P2905461629642307148.a]
    · have hL : P3518915610609097970.a n =
          P3518915610609097970.a (n - 1) + P3518915610609097970.a (n - 6) -
            P3518915610609097970.a (n - 7) := by
        simp only [P3518915610609097970.a, SequenceMachineLib.memo_apply]
        rw [SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 1, 1, 1]
          [1, -1, 0, 0, 0, 0, -1, 1] n (by show 7 ≤ n; omega)
          (by show 8 ≤ n + 1; omega)]
        have hlen : ([1, -1, 0, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 7 := rfl
        rw [hlen]
        simp [Finset.sum_range_succ, List.getD] <;> ring
      have c1 : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
      have c6 : (((n - 6 : ℕ) : ℤ)) = (n : ℤ) - 6 := by omega
      have c7 : (((n - 7 : ℕ) : ℤ)) = (n : ℤ) - 7 := by omega
      rw [hL, ih (n - 1) (by omega), ih (n - 6) (by omega), ih (n - 7) (by omega),
        hform n, hform (n - 1), hform (n - 6), hform (n - 7), c1, c6, c7]
      omega
