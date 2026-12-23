import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[A011658(n)]+n` -/
theorem A047295.P7157693128168111084.correct : A047295.P7157693128168111084.Spec := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n IH
  have hf : ∀ k, P7157693128168111084.f1 k = ⌊((k % 5 : ℕ) : ℚ) / 3⌋ := by
    intro k
    simp [P7157693128168111084.f1, A011658, A011658.P3347196697129483831.a]
  have hB : ∀ k, A047295 (k + 1) = SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] k := by
    intro k
    simp [A047295, A047295.P5352639374162182621.a]
  have hb0 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hstep : ∀ k, 0 < k → P7157693128168111084.a k = P7157693128168111084.a (k - 1) + P7157693128168111084.f1 k + 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := (⟨k - 1, by omega⟩ : ∃ m, k = m + 1)
    simp [P7157693128168111084.a, Finset.sum_range_succ] <;> ring
  rw [hB n]
  by_cases hn : n < 6
  · interval_cases n <;> simp [P7157693128168111084.a, P7157693128168111084.f1, A011658, A011658.P3347196697129483831.a, Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4, hb5] <;> norm_num
  · push_neg at hn
    have hfper : P7157693128168111084.f1 n = P7157693128168111084.f1 (n - 5) := by
      have hmod : n % 5 = (n - 5) % 5 := by omega
      rw [hf n, hf (n - 5), hmod]
    have en := hstep n (by omega)
    have e5 := hstep (n - 5) (by omega)
    rw [show n - 5 - 1 = n - 6 by omega] at e5
    have hrecS : P7157693128168111084.a n = P7157693128168111084.a (n - 1) + P7157693128168111084.a (n - 5) - P7157693128168111084.a (n - 6) := by
      linarith
    have hBrec : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
      have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n (by simp; omega) (by simp; omega)
      rw [h]
      simp [Finset.sum_range_succ] <;> ring
    have h1 := IH (n - 1) (by omega)
    have h5 := IH (n - 5) (by omega)
    have h6 := IH (n - 6) (by omega)
    rw [hB (n - 1)] at h1
    rw [hB (n - 5)] at h5
    rw [hB (n - 6)] at h6
    rw [hBrec, ← h1, ← h5, ← h6]
    exact hrecS
