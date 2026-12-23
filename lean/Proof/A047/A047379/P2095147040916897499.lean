import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((2x+2x^2+x^3+2x^4)/(1-x-x^4+x^5))` -/
theorem A047379.P2095147040916897499.correct : A047379.P2095147040916897499.Spec := by
  show ∀ n, P2095147040916897499.a n = A047379 (n + 1)
  have ha : ∀ k : ℕ, P2095147040916897499.a k =
      SequenceMachineLib.ogf [0, 2, 2, 1, 2] [1, -1, 0, 0, -1, 1] k := by
    intro k
    simp [P2095147040916897499.a]
  have e : ∀ m : ℕ, A047379 (m + 1) = ⌊(7 * ((m : ℚ) + 1) - 5) / 4⌋ := by
    intro m
    simp [A047379, A047379.P17549480005259058231.a]
  have hstep : ∀ k : ℕ, A047379 (k + 5) = A047379 (k + 1) + 7 := by
    intro k
    have hr : (7 * (((k + 4 : ℕ) : ℚ) + 1) - 5) / 4 =
        (7 * ((k : ℚ) + 1) - 5) / 4 + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    have hk5 : k + 5 = (k + 4) + 1 := by omega
    rw [hk5, e (k + 4), e k, hr, Int.floor_add_intCast]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> rw [ha, SequenceMachineLib.ogf_apply] <;> simp only [← ha] <;> simp [Finset.sum_range_succ, List.getD, ih] <;> norm_num [A047379, A047379.P17549480005259058231.a]
    · have hL : P2095147040916897499.a n =
          P2095147040916897499.a (n - 1) + P2095147040916897499.a (n - 4) -
            P2095147040916897499.a (n - 5) := by
        simp only [P2095147040916897499.a, SequenceMachineLib.memo_apply]
        rw [SequenceMachineLib.ogf_eq_lags [0, 2, 2, 1, 2] [1, -1, 0, 0, -1, 1] n
          (by show 5 ≤ n; omega) (by show 6 ≤ n + 1; omega)]
        have hlen : ([1, -1, 0, 0, -1, 1] : List ℤ).length - 1 = 5 := rfl
        rw [hlen]
        simp [Finset.sum_range_succ, List.getD] <;> ring
      rw [hL, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
      have f1 : n - 1 + 1 = n := by omega
      have f2 : n - 4 + 1 = n - 3 := by omega
      have f3 : n - 5 + 1 = n - 4 := by omega
      rw [f1, f2, f3]
      have s1 : A047379 (n + 1) = A047379 (n - 3) + 7 := by
        have h := hstep (n - 4)
        have g1 : n - 4 + 5 = n + 1 := by omega
        have g2 : n - 4 + 1 = n - 3 := by omega
        rw [g1, g2] at h
        exact h
      have s2 : A047379 n = A047379 (n - 4) + 7 := by
        have h := hstep (n - 5)
        have g1 : n - 5 + 5 = n := by omega
        have g2 : n - 5 + 1 = n - 4 := by omega
        rw [g1, g2] at h
        exact h
      omega
