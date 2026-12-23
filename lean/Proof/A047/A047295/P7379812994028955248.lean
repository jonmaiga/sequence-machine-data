import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[((2*n)%5)%2]+n` -/
theorem A047295.P7379812994028955248.correct : A047295.P7379812994028955248.Spec := by
  intro n
  have hA : ∀ m, A047295 (m + 1) = SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] m := by
    intro m
    simp [A047295, A047295.P5352639374162182621.a]
  have hfper : ∀ k, P7379812994028955248.f1 (k + 5) = P7379812994028955248.f1 k := by
    intro k
    simp only [P7379812994028955248.f1, SequenceMachineLib.memo_apply]
    have hmod : 2 * (k + 5) % 5 = 2 * k % 5 := by
      have e : 2 * (k + 5) = 2 * k + 10 := by ring
      rw [e, Nat.add_mod]
      simp [Nat.mod_mod]
    rw [hmod]
  have hstep : ∀ k, P7379812994028955248.a (k + 1) = P7379812994028955248.a k + P7379812994028955248.f1 (k + 1) + 1 := by
    intro k
    simp only [P7379812994028955248.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    ring
  have hrecA : ∀ k, (P7379812994028955248.a (k + 6) : ℤ) = (P7379812994028955248.a (k + 5) : ℤ) + (P7379812994028955248.a (k + 1) : ℤ) - (P7379812994028955248.a k : ℤ) := by
    intro k
    have h1 : P7379812994028955248.a (k + 6) = P7379812994028955248.a (k + 5) + P7379812994028955248.f1 (k + 6) + 1 := hstep (k + 5)
    have h2 : P7379812994028955248.a (k + 1) = P7379812994028955248.a k + P7379812994028955248.f1 (k + 1) + 1 := hstep k
    have hf : P7379812994028955248.f1 (k + 6) = P7379812994028955248.f1 (k + 1) := hfper (k + 1)
    have h1z : (P7379812994028955248.a (k + 6) : ℤ) = (P7379812994028955248.a (k + 5) : ℤ) + (P7379812994028955248.f1 (k + 6) : ℤ) + 1 := by
      exact_mod_cast h1
    have h2z : (P7379812994028955248.a (k + 1) : ℤ) = (P7379812994028955248.a k : ℤ) + (P7379812994028955248.f1 (k + 1) : ℤ) + 1 := by
      exact_mod_cast h2
    have hfz : (P7379812994028955248.f1 (k + 6) : ℤ) = (P7379812994028955248.f1 (k + 1) : ℤ) := by
      exact_mod_cast hf
    omega
  have hogf : ∀ k, SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k + 6) = SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k + 5) + SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k + 1) - SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] k := by
    intro k
    have hn : ([0, 1, 1, 2, 2, 1] : List ℤ).length ≤ k + 6 := by
      show 6 ≤ k + 6
      omega
    have hd : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ k + 6 + 1 := by
      show 7 ≤ k + 6 + 1
      omega
    rw [SequenceMachineLib.ogf_eq_lags _ _ _ hn hd]
    norm_num [Finset.sum_range_succ, List.getD] <;> ring
  have hb0 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    norm_num [List.getD]
  have hb1 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0]
  have hb2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1, hb2, hb3, hb4]
  induction n using Nat.strong_induction_on
  rename_i n ih
  rw [hA n]
  by_cases hn : n < 6
  · interval_cases n <;> norm_num [P7379812994028955248.a, P7379812994028955248.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4, hb5]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have ih1 := ih (k + 5) (by omega)
    have ih2 := ih (k + 1) (by omega)
    have ih3 := ih k (by omega)
    rw [hA (k + 5)] at ih1
    rw [hA (k + 1)] at ih2
    rw [hA k] at ih3
    rw [hogf k, ← ih1, ← ih2, ← ih3]
    exact hrecA k
