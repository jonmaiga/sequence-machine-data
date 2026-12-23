import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, a(n-4))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3, a(4)=2` -/
theorem A047286.P6889522122730190299.correct : A047286.P6889522122730190299.Spec := by
  have hf0 : P6889522122730190299.f1 0 = 1 := by
    unfold P6889522122730190299.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf1 : P6889522122730190299.f1 1 = 1 := by
    unfold P6889522122730190299.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf2 : P6889522122730190299.f1 2 = 1 := by
    unfold P6889522122730190299.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf3 : P6889522122730190299.f1 3 = 3 := by
    unfold P6889522122730190299.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf4 : P6889522122730190299.f1 4 = 2 := by
    unfold P6889522122730190299.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf_step : ∀ n : ℕ, 5 ≤ n →
      P6889522122730190299.f1 n = Nat.gcd 6 (P6889522122730190299.f1 (n - 4)) := by
    intro n hn
    unfold P6889522122730190299.f1
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 4 < n by omega]
  have hb0 : A047286.P1797588909138045173.a 0 = 1 := by
    unfold A047286.P1797588909138045173.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb1 : A047286.P1797588909138045173.a 1 = 2 := by
    unfold A047286.P1797588909138045173.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb2 : A047286.P1797588909138045173.a 2 = 3 := by
    unfold A047286.P1797588909138045173.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb3 : A047286.P1797588909138045173.a 3 = 6 := by
    unfold A047286.P1797588909138045173.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb4 : A047286.P1797588909138045173.a 4 = 8 := by
    unfold A047286.P1797588909138045173.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb_step : ∀ n : ℕ, 5 ≤ n →
      A047286.P1797588909138045173.a n =
        A047286.P1797588909138045173.a (n - 1) +
        A047286.P1797588909138045173.a (n - 4) -
        A047286.P1797588909138045173.a (n - 5) := by
    intro n hn
    unfold A047286.P1797588909138045173.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
  have hf_div : ∀ k : ℕ, P6889522122730190299.f1 k ∣ 6 := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk : k < 5
    · interval_cases k <;> simp only [hf0, hf1, hf2, hf3, hf4] <;> decide
    · have hk5 : 5 ≤ k := by omega
      rw [hf_step k hk5]
      exact Nat.gcd_dvd_left 6 _
  have hsum_succ : ∀ m : ℕ, (P6889522122730190299.a (m + 1) : ℤ) =
      (P6889522122730190299.a m : ℤ) + (P6889522122730190299.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P6889522122730190299.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    push_cast
    ring
  have hmain : ∀ n : ℕ, (P6889522122730190299.a n : ℤ) =
      A047286.P1797588909138045173.a n := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn : n < 5
    · interval_cases n <;>
        norm_num [P6889522122730190299.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ,
          hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
    · have hn5 : 5 ≤ n := by omega
      have hfn : P6889522122730190299.f1 n = P6889522122730190299.f1 (n - 4) := by
        rw [hf_step n hn5, Nat.gcd_comm]
        apply Nat.gcd_eq_left_iff_dvd.mpr
        exact hf_div (n - 4)
      have hfn_int : (P6889522122730190299.f1 n : ℤ) =
          (P6889522122730190299.f1 (n - 4) : ℤ) := by
        exact_mod_cast hfn
      have ih1 := ih (n - 1) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have ih5 := ih (n - 5) (by omega)
      have hb := hb_step n hn5
      have hcum : (P6889522122730190299.a n : ℤ) =
          (P6889522122730190299.a (n - 1) : ℤ) + (P6889522122730190299.f1 n : ℤ) := by
        have h := hsum_succ (n - 1)
        rw [show n - 1 + 1 = n by omega] at h
        exact h
      have hcum4 : (P6889522122730190299.a (n - 4) : ℤ) =
          (P6889522122730190299.a (n - 5) : ℤ) + (P6889522122730190299.f1 (n - 4) : ℤ) := by
        have h := hsum_succ (n - 5)
        rw [show n - 5 + 1 = n - 4 by omega] at h
        exact h
      rw [hcum, hb, ← ih1, ← ih4, ← ih5]
      linarith [hcum4, hfn_int]
  intro n
  rw [hmain n]
  simp only [A047286, Nat.add_sub_cancel]
