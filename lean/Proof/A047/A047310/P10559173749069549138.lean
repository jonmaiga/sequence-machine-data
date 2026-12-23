import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((x+2x^2+x^3+x^4+x^5+x^6)/(1-x-x^6+x^7))` -/
theorem A047310.P10559173749069549138.correct : A047310.P10559173749069549138.Spec := by
  show ∀ n, P10559173749069549138.a n = A047310 (n + 1)
  have ha : ∀ k : ℕ, P10559173749069549138.a k =
      SequenceMachineLib.ogf [0, 1, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, 0, -1, 1] k := by
    intro k
    simp [P10559173749069549138.a]
  have hform : ∀ k : ℕ, A047310 (k + 1) = ((k : ℤ) + 1) +
      ⌊((k : ℤ) - 2 : ℚ) / 6⌋ := by
    intro k
    simp [A047310, A047310.P10678796183830068591.a]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 7
    · interval_cases n <;> rw [ha, SequenceMachineLib.ogf_apply] <;> simp only [← ha] <;> simp [Finset.sum_range_succ, List.getD, ih] <;> norm_num [A047310, A047310.P10678796183830068591.a]
    · have hL : P10559173749069549138.a n =
          P10559173749069549138.a (n - 1) + P10559173749069549138.a (n - 6) -
            P10559173749069549138.a (n - 7) := by
        simp only [P10559173749069549138.a, SequenceMachineLib.memo_apply]
        rw [SequenceMachineLib.ogf_eq_lags [0, 1, 2, 1, 1, 1, 1]
          [1, -1, 0, 0, 0, 0, -1, 1] n (by show 7 ≤ n; omega)
          (by show 8 ≤ n + 1; omega)]
        have hlen : ([1, -1, 0, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 7 := rfl
        have h1 : ([1, -1, 0, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
        have h2 : ([1, -1, 0, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
        have h3 : ([1, -1, 0, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
        have h4 : ([1, -1, 0, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
        have h5 : ([1, -1, 0, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = 0 := rfl
        have h6 : ([1, -1, 0, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = -1 := rfl
        have h7 : ([1, -1, 0, 0, 0, 0, -1, 1] : List ℤ).getD 7 0 = 1 := rfl
        rw [hlen]
        simp [Finset.sum_range_succ, h1, h2, h3, h4, h5, h6, h7] <;> ring
      rw [hL, ih (n - 1) (by omega), ih (n - 6) (by omega),
        ih (n - 7) (by omega), hform n, hform (n - 1), hform (n - 6), hform (n - 7)]
      have hf1 : ⌊(((n - 1 : ℕ) : ℤ) - 2 : ℚ) / 6⌋ =
          ⌊(((n - 7 : ℕ) : ℤ) - 2 : ℚ) / 6⌋ + 1 := by
        have e : (((n - 1 : ℕ) : ℤ) - 2 : ℚ) / 6 =
            (((n - 7 : ℕ) : ℤ) - 2 : ℚ) / 6 + 1 := by
          have hc1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          have hc7 : ((n - 7 : ℕ) : ℤ) = (n : ℤ) - 7 := by omega
          rw [hc1, hc7]
          push_cast
          ring
        rw [e, Int.floor_add_one]
      have hf2 : ⌊((n : ℤ) - 2 : ℚ) / 6⌋ =
          ⌊(((n - 6 : ℕ) : ℤ) - 2 : ℚ) / 6⌋ + 1 := by
        have e : ((n : ℤ) - 2 : ℚ) / 6 =
            (((n - 6 : ℕ) : ℤ) - 2 : ℚ) / 6 + 1 := by
          have hc6 : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by omega
          rw [hc6]
          push_cast
          ring
        rw [e, Int.floor_add_one]
      rw [hf1, hf2]
      have hc1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hc6 : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by omega
      have hc7 : ((n - 7 : ℕ) : ℤ) = (n : ℤ) - 7 := by omega
      rw [hc1, hc6, hc7]
      ring
