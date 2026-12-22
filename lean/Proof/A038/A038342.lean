import Prog.A038.A0383
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A038342: G.f.: 1/(1 - 3 x - 3 x^2 + 4 x^3 + x^4 - x^5). -/
theorem A038342.anchor (n : ℕ) :
    (A038342 n : ℚ) = coeff n ((1 - 3 * X - 3 * X ^ 2 + 4 * X ^ 3 + X ^ 4 - X ^ 5)⁻¹) := by
  have step : ∀ k, A038342.P6399310212395469356.a (k + 5) =
      3 * A038342.P6399310212395469356.a (k + 4) + 3 * A038342.P6399310212395469356.a (k + 3) - 4 * A038342.P6399310212395469356.a (k + 2) - A038342.P6399310212395469356.a (k + 1) + A038342.P6399310212395469356.a k := by
    intro k
    unfold A038342.P6399310212395469356.a
    rw [SequenceMachineLib.rec_of_le (n := k + 5) _ _ (by simp)]
    simp only [show k + 5 - 1 < k + 5 by omega, show k + 5 - 2 < k + 5 by omega, show k + 5 - 3 < k + 5 by omega, show k + 5 - 4 < k + 5 by omega, show k + 5 - 5 < k + 5 by omega, show k + 4 < k + 5 by omega, show k + 3 < k + 5 by omega, show k + 2 < k + 5 by omega, show k + 1 < k + 5 by omega, show k < k + 5 by omega, show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega, show k + 5 - 5 = k by omega, ↓reduceIte]
  have v0 : A038342.P6399310212395469356.a 0 = 1 := by
    unfold A038342.P6399310212395469356.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A038342.P6399310212395469356.a 1 = 3 := by
    unfold A038342.P6399310212395469356.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A038342.P6399310212395469356.a 2 = 12 := by
    unfold A038342.P6399310212395469356.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have v3 : A038342.P6399310212395469356.a 3 = 41 := by
    unfold A038342.P6399310212395469356.a
    rw [SequenceMachineLib.rec_of_lt (n := 3) _ _ (by simp)]
    rfl
  have v4 : A038342.P6399310212395469356.a 4 = 146 := by
    unfold A038342.P6399310212395469356.a
    rw [SequenceMachineLib.rec_of_lt (n := 4) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [1] [1, -3, -3, 4, 1, -1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -3, -3, 4, 1, -1] 1 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -3, -3, 4, 1, -1] 2 = 12 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -3, -3, 4, 1, -1] 3 = 41 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [1] [1, -3, -3, 4, 1, -1] 4 = 146 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A038342.P6399310212395469356.a n = SequenceMachineLib.ogf [1] [1, -3, -3, 4, 1, -1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -3, -3, 4, 1, -1]) [3, 3, -4, -1, 1] 5 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 5) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, o0, o1, o2, o3, o4] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -3, -3, 4, 1, -1] rfl (P := (1)) (Q := (1 - 3 * X - 3 * X ^ 2 + 4 * X ^ 3 + X ^ 4 - X ^ 5))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A038342, hA]
