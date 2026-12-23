import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, n%2)]-5` -/
theorem A047353.P13488814547925949734.correct : A047353.P13488814547925949734.Spec := by
  intro n
  have hA : ∀ k : ℕ, A047353 (k + 1) =
      SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] k := by
    intro k
    simp [A047353, A047353.P5294967229745442520.a]
  rw [hA n]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 3
    · have hf0 : P13488814547925949734.f1 0 = 6 := by
        norm_num [P13488814547925949734.f1]
      have hf1 : P13488814547925949734.f1 1 = 1 := by
        norm_num [P13488814547925949734.f1]
      have hf2 : P13488814547925949734.f1 2 = 6 := by
        norm_num [P13488814547925949734.f1]
      have hog0 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 0 = 1 := by
        rw [SequenceMachineLib.ogf_zero]
        decide
      have hog1 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 1 = 2 := by
        rw [SequenceMachineLib.ogf_apply]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        rw [hog0]
        decide
      have hog2 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 2 = 8 := by
        rw [SequenceMachineLib.ogf_apply]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        rw [hog0, hog1]
        decide
      have ha0 : P13488814547925949734.a 0 = 1 := by
        simp only [P13488814547925949734.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0]
        norm_num
      have ha1 : P13488814547925949734.a 1 = 2 := by
        simp only [P13488814547925949734.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0, hf1]
        norm_num
      have ha2 : P13488814547925949734.a 2 = 8 := by
        simp only [P13488814547925949734.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0, hf1, hf2]
        norm_num
      interval_cases n
      · rw [ha0, hog0]
      · rw [ha1, hog1]
      · rw [ha2, hog2]
    · have hn3 : 3 ≤ n := by omega
      have hdiff : ∀ m : ℕ, P13488814547925949734.a (m + 1) =
          P13488814547925949734.a m + (P13488814547925949734.f1 (m + 1) : ℤ) := by
        intro m
        simp only [P13488814547925949734.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ]
        push_cast
        ring
      have hfper2 : ∀ j : ℕ, P13488814547925949734.f1 (j + 2) =
          P13488814547925949734.f1 j := by
        intro j
        have hmod : (j + 2) % 2 = j % 2 := by omega
        simp only [P13488814547925949734.f1, SequenceMachineLib.memo_apply, hmod]
      have hfper : P13488814547925949734.f1 n =
          P13488814547925949734.f1 (n - 2) := by
        have h := hfper2 (n - 2)
        rw [show (n - 2) + 2 = n by omega] at h
        exact h
      have h_rec_a : P13488814547925949734.a n =
          P13488814547925949734.a (n - 1) + P13488814547925949734.a (n - 2) -
            P13488814547925949734.a (n - 3) := by
        have h1 := hdiff (n - 1)
        have h2 := hdiff (n - 3)
        rw [show (n - 1) + 1 = n by omega, hfper] at h1
        rw [show (n - 3) + 1 = n - 2 by omega] at h2
        linarith
      have h := SequenceMachineLib.ogf_eq_lags [1, 1, 5] [1, -1, -1, 1] n
        (by show 3 ≤ n; omega) (by show 4 ≤ n + 1; omega)
      simp [Finset.sum_range_succ] at h
      have h_rec_b : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] n =
          SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (n - 1) +
            SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (n - 2) -
            SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (n - 3) := by
        linarith
      rw [h_rec_b, ← ih (n - 1) (by omega), ← ih (n - 2) (by omega),
        ← ih (n - 3) (by omega)]
      exact h_rec_a
