import Prog.A234.A2342
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A234272: G.f.: (1+4*x+x^2)/(1-4*x+x^2). -/
theorem A234272.anchor (n : ℕ) :
    (A234272 n : ℚ) = coeff n ((1 + 4 * X + X ^ 2) * (1 - 4 * X + X ^ 2)⁻¹) := by
  have step : ∀ k, A234272.P6511088581616772627.a (k + 3) =
      4 * A234272.P6511088581616772627.a (k + 2) - A234272.P6511088581616772627.a (k + 1) := by
    intro k
    unfold A234272.P6511088581616772627.a
    rw [SequenceMachineLib.rec_of_le (n := k + 3) _ _ (by simp)]
    simp only [show k + 3 - 1 < k + 3 by omega, show k + 3 - 2 < k + 3 by omega, show k + 2 < k + 3 by omega, show k + 1 < k + 3 by omega, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, ↓reduceIte]
  have v0 : A234272.P6511088581616772627.a 0 = 1 := by
    unfold A234272.P6511088581616772627.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A234272.P6511088581616772627.a 1 = 8 := by
    unfold A234272.P6511088581616772627.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A234272.P6511088581616772627.a 2 = 32 := by
    unfold A234272.P6511088581616772627.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [1, 4, 1] [1, -4, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1, 4, 1] [1, -4, 1] 1 = 8 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1, 4, 1] [1, -4, 1] 2 = 32 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A234272.P6511088581616772627.a n = SequenceMachineLib.ogf [1, 4, 1] [1, -4, 1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1, 4, 1] [1, -4, 1]) [4, -1] 3 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 3) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, o0, o1, o2] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, 4, 1] [1, -4, 1] rfl (P := (1 + 4 * X + X ^ 2)) (Q := (1 - 4 * X + X ^ 2))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A234272, hA]
