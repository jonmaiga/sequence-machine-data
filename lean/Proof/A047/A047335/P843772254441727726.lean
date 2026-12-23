import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[6^and(1, n)]-1` -/
theorem A047335.P843772254441727726.correct : A047335.P843772254441727726.Spec := by
  intro n
  have hR : ∀ k : ℕ, A047335 (k + 1)
      = SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] k := by
    intro k
    simp [A047335, A047335.P12690124925231980011.a]
  have ha_succ : ∀ m : ℕ, P843772254441727726.a (m + 1)
      = P843772254441727726.a m + (P843772254441727726.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P843772254441727726.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    push_cast
    ring
  have hf2 : ∀ m : ℕ, P843772254441727726.f1 (m + 2)
      = P843772254441727726.f1 m := by
    intro m
    have hland : ∀ k : ℕ, Nat.land 1 k = k % 2 := fun k => by simp
    simp only [P843772254441727726.f1, SequenceMachineLib.memo_apply, hland]
    rw [show (m + 2) % 2 = m % 2 by omega]
  have hn1 : ([0, 6, 1] : List ℤ).getD 1 0 = 6 := rfl
  have hn2 : ([0, 6, 1] : List ℤ).getD 2 0 = 1 := rfl
  have hd1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hd2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := rfl
  have hd3 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := rfl
  have hg0 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 0 = 0 := by
    have h := SequenceMachineLib.ogf_zero [0, 6, 1] [1, -1, -1, 1]
    simpa using h
  have hg1 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 1 = 6 := by
    have h := SequenceMachineLib.ogf_succ [0, 6, 1] [1, -1, -1, 1] 0
    simpa [Finset.sum_range_succ, hg0, hn1, hd1] using h
  have hg2 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 2 = 7 := by
    have h := SequenceMachineLib.ogf_succ [0, 6, 1] [1, -1, -1, 1] 1
    simpa [Finset.sum_range_succ, hg0, hg1, hn2, hd1, hd2] using h
  refine Nat.strong_induction_on n ?_
  intro n ih
  rw [hR n]
  by_cases hn : 3 ≤ n
  · have ih1 := ih (n - 1) (by omega)
    rw [hR (n - 1)] at ih1
    have ih2 := ih (n - 2) (by omega)
    rw [hR (n - 2)] at ih2
    have ih3 := ih (n - 3) (by omega)
    rw [hR (n - 3)] at ih3
    have hrec := SequenceMachineLib.ogf_eq_lags [0, 6, 1] [1, -1, -1, 1] n
      (by show 3 ≤ n; omega) (by show 4 ≤ n + 1; omega)
    norm_num [Finset.sum_range_succ, hd1, hd2, hd3] at hrec
    have e1 : P843772254441727726.a n
        = P843772254441727726.a (n - 1) + (P843772254441727726.f1 n : ℤ) := by
      have h := ha_succ (n - 1)
      rw [show n - 1 + 1 = n by omega] at h
      exact h
    have e2 : P843772254441727726.a (n - 2)
        = P843772254441727726.a (n - 3) + (P843772254441727726.f1 (n - 2) : ℤ) := by
      have h := ha_succ (n - 3)
      rw [show n - 3 + 1 = n - 2 by omega] at h
      exact h
    have ef : P843772254441727726.f1 n = P843772254441727726.f1 (n - 2) := by
      have h := hf2 (n - 2)
      rw [show n - 2 + 2 = n by omega] at h
      exact h
    have efZ : (P843772254441727726.f1 n : ℤ)
        = (P843772254441727726.f1 (n - 2) : ℤ) := by exact_mod_cast ef
    linarith
  · have hnlt : n < 3 := by omega
    interval_cases n <;> norm_num [P843772254441727726.a,
      P843772254441727726.f1, Finset.sum_range_succ, hg0, hg1, hg2]
