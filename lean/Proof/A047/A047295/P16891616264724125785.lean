import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(n%5/3)]+n` -/
theorem A047295.P16891616264724125785.correct : A047295.P16891616264724125785.Spec := by
  intro n
  have hfper : ∀ j : ℕ, A047295.P16891616264724125785.f1 (j + 5) =
      A047295.P16891616264724125785.f1 j := by
    intro j
    simp only [A047295.P16891616264724125785.f1, SequenceMachineLib.memo_apply]
    have hmod : (j + 5) % 5 = j % 5 := by omega
    rw [hmod]
  have hf0 : A047295.P16891616264724125785.f1 0 = 0 := by
    simp only [A047295.P16891616264724125785.f1, SequenceMachineLib.memo_apply]
    norm_num [Int.floor_eq_iff]
  have hf1 : A047295.P16891616264724125785.f1 1 = 0 := by
    simp only [A047295.P16891616264724125785.f1, SequenceMachineLib.memo_apply]
    norm_num [Int.floor_eq_iff]
  have hf2 : A047295.P16891616264724125785.f1 2 = 0 := by
    simp only [A047295.P16891616264724125785.f1, SequenceMachineLib.memo_apply]
    norm_num [Int.floor_eq_iff]
  have hf3 : A047295.P16891616264724125785.f1 3 = 1 := by
    simp only [A047295.P16891616264724125785.f1, SequenceMachineLib.memo_apply]
    norm_num [Int.floor_eq_iff]
  have hf4 : A047295.P16891616264724125785.f1 4 = 1 := by
    simp only [A047295.P16891616264724125785.f1, SequenceMachineLib.memo_apply]
    norm_num [Int.floor_eq_iff]
  have hf5 : A047295.P16891616264724125785.f1 5 = 0 := by
    simp only [A047295.P16891616264724125785.f1, SequenceMachineLib.memo_apply]
    norm_num [Int.floor_eq_iff]
  have stepA : ∀ k : ℕ, A047295.P16891616264724125785.a (k + 1) =
      A047295.P16891616264724125785.a k +
      A047295.P16891616264724125785.f1 (k + 1) + 1 := by
    intro k
    simp only [A047295.P16891616264724125785.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hA0 : A047295.P16891616264724125785.a 0 = 0 := by
    simp only [A047295.P16891616264724125785.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0] <;> norm_num
  have hA1 : A047295.P16891616264724125785.a 1 = 1 := by
    simp only [A047295.P16891616264724125785.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1] <;> norm_num
  have hA2 : A047295.P16891616264724125785.a 2 = 2 := by
    simp only [A047295.P16891616264724125785.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2] <;> norm_num
  have hA3 : A047295.P16891616264724125785.a 3 = 4 := by
    simp only [A047295.P16891616264724125785.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3] <;> norm_num
  have hA4 : A047295.P16891616264724125785.a 4 = 6 := by
    simp only [A047295.P16891616264724125785.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hf4] <;> norm_num
  have hA5 : A047295.P16891616264724125785.a 5 = 7 := by
    simp only [A047295.P16891616264724125785.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5] <;> norm_num
  have hb0 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero, List.getD]
  have hb1 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, List.getD, hb0]
  have hb2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, List.getD, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, List.getD, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, List.getD, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, List.getD, hb0, hb1, hb2, hb3, hb4]
  have recA : ∀ t : ℕ, A047295.P16891616264724125785.a (t + 6) =
      A047295.P16891616264724125785.a (t + 6 - 1) +
      A047295.P16891616264724125785.a (t + 6 - 5) -
      A047295.P16891616264724125785.a (t + 6 - 6) := by
    intro t
    rw [show t + 6 - 1 = t + 5 by omega, show t + 6 - 5 = t + 1 by omega,
      show t + 6 - 6 = t by omega]
    have step6 := stepA (t + 5)
    rw [show t + 5 + 1 = t + 6 by omega] at step6
    have step1 := stepA t
    have hfp : A047295.P16891616264724125785.f1 (t + 6) =
        A047295.P16891616264724125785.f1 (t + 1) := by
      have h := hfper (t + 1)
      rw [show t + 1 + 5 = t + 6 by omega] at h
      exact h
    rw [hfp] at step6
    rw [step6, step1]
    ring
  have recB : ∀ t : ℕ,
      SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (t + 6) =
      SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (t + 6 - 1) +
      SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (t + 6 - 5) -
      SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (t + 6 - 6) := by
    intro t
    have hlen1 : ([0, 1, 1, 2, 2, 1] : List ℤ).length ≤ t + 6 := by
      show 6 ≤ t + 6
      omega
    have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ t + 6 + 1 := by
      show 7 ≤ t + 6 + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1]
      (t + 6) hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ, List.getD] <;> ring
  have key : ∀ n : ℕ, A047295.P16891616264724125785.a n =
      SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn : n < 6
    · interval_cases n <;> simp [hA0, hA1, hA2, hA3, hA4, hA5, hb0, hb1, hb2, hb3, hb4, hb5]
    · obtain ⟨t, rfl⟩ : ∃ t, n = t + 6 := ⟨n - 6, by omega⟩
      rw [recA t, recB t, ih (t + 6 - 1) (by omega), ih (t + 6 - 5) (by omega),
        ih (t + 6 - 6) (by omega)]
  simpa [A047295, A047295.P5352639374162182621.a] using key n
