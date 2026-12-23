import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, a(n-4))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=3` -/
theorem A047372.P10233327695839805022.correct : A047372.P10233327695839805022.Spec := by
  have hf0 : P10233327695839805022.f1 0 = 1 := by
    unfold P10233327695839805022.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf1 : P10233327695839805022.f1 1 = 1 := by
    unfold P10233327695839805022.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf2 : P10233327695839805022.f1 2 = 1 := by
    unfold P10233327695839805022.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf3 : P10233327695839805022.f1 3 = 2 := by
    unfold P10233327695839805022.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf4 : P10233327695839805022.f1 4 = 3 := by
    unfold P10233327695839805022.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hB0 : A047372.P3641374813680755785.a 0 = 1 := by
    unfold A047372.P3641374813680755785.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hB1 : A047372.P3641374813680755785.a 1 = 2 := by
    unfold A047372.P3641374813680755785.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hB2 : A047372.P3641374813680755785.a 2 = 3 := by
    unfold A047372.P3641374813680755785.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hB3 : A047372.P3641374813680755785.a 3 = 5 := by
    unfold A047372.P3641374813680755785.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hB4 : A047372.P3641374813680755785.a 4 = 8 := by
    unfold A047372.P3641374813680755785.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf_step : ∀ n : ℕ, 5 ≤ n →
      P10233327695839805022.f1 n = Nat.gcd 6 (P10233327695839805022.f1 (n - 4)) := by
    intro n hn
    unfold P10233327695839805022.f1
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 4 < n by omega]
  have hB_step : ∀ n : ℕ, 5 ≤ n →
      A047372.P3641374813680755785.a n =
        A047372.P3641374813680755785.a (n - 1) +
        A047372.P3641374813680755785.a (n - 4) -
        A047372.P3641374813680755785.a (n - 5) := by
    intro n hn
    unfold A047372.P3641374813680755785.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
  have hf_mem : ∀ n : ℕ, 1 ≤ n →
      P10233327695839805022.f1 n = 1 ∨ P10233327695839805022.f1 n = 2 ∨
        P10233327695839805022.f1 n = 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hlt : n < 5
      · interval_cases n
        · exact Or.inl hf1
        · exact Or.inl hf2
        · exact Or.inr (Or.inl hf3)
        · exact Or.inr (Or.inr hf4)
      · have hge : 5 ≤ n := by omega
        rw [hf_step n hge]
        have hprev := ih (n - 4) (by omega) (by omega)
        rcases hprev with h | h | h <;> rw [h] <;> decide
  have hf_period : ∀ n : ℕ, 1 ≤ n →
      P10233327695839805022.f1 (n + 4) = P10233327695839805022.f1 n := by
    intro n hn
    have hge : 5 ≤ n + 4 := by omega
    rw [hf_step (n + 4) hge, show n + 4 - 4 = n by omega]
    rcases hf_mem n hn with h | h | h <;> rw [h] <;> decide
  have hsum_succ : ∀ m : ℕ, (P10233327695839805022.a (m + 1) : ℤ) =
      (P10233327695839805022.a m : ℤ) + (P10233327695839805022.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P10233327695839805022.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    push_cast
    ring
  have hmain : ∀ n : ℕ, (P10233327695839805022.a n : ℤ) =
      A047372.P3641374813680755785.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hlt : n < 5
      · interval_cases n <;>
          simp [P10233327695839805022.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ,
            hf0, hf1, hf2, hf3, hf4, hB0, hB1, hB2, hB3, hB4]
      · have hge : 5 ≤ n := by omega
        have hn1 : (P10233327695839805022.a n : ℤ) =
            (P10233327695839805022.a (n - 1) : ℤ) + (P10233327695839805022.f1 n : ℤ) := by
          have h := hsum_succ (n - 1)
          rwa [show n - 1 + 1 = n by omega] at h
        have hdiff : (P10233327695839805022.f1 (n - 4) : ℤ) =
            (P10233327695839805022.a (n - 4) : ℤ) - (P10233327695839805022.a (n - 5) : ℤ) := by
          have h := hsum_succ (n - 5)
          rw [show n - 5 + 1 = n - 4 by omega] at h
          linarith
        have hfn : P10233327695839805022.f1 n = P10233327695839805022.f1 (n - 4) := by
          have h := hf_period (n - 4) (by omega)
          rwa [show n - 4 + 4 = n by omega] at h
        have hfnZ : (P10233327695839805022.f1 n : ℤ) =
            (P10233327695839805022.f1 (n - 4) : ℤ) := by
          exact_mod_cast hfn
        rw [hn1, hB_step n hge,
          ← ih (n - 1) (by omega), ← ih (n - 4) (by omega), ← ih (n - 5) (by omega)]
        linarith
  intro n
  rw [hmain n]
  simp only [A047372, Nat.add_sub_cancel]
