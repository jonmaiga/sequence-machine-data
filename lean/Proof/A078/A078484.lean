import Prog.A078.A0784
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A078484: G.f.: -x*(1-2*x+2*x^2)/(2*x^3-4*x^2+4*x-1). -/
theorem A078484.anchor (n : ℕ) :
    (A078484 n : ℚ) = coeff n ((-X * (1 - 2 * X + 2 * X ^ 2)) * (2 * X ^ 3 - 4 * X ^ 2 + 4 * X - 1)⁻¹) := by
  have step : ∀ k, A078484.P7462744529974171622.a (k + 4) =
      4 * A078484.P7462744529974171622.a (k + 3) - 4 * A078484.P7462744529974171622.a (k + 2) + 2 * A078484.P7462744529974171622.a (k + 1) := by
    intro k
    unfold A078484.P7462744529974171622.a
    rw [SequenceMachineLib.rec_of_le (n := k + 4) _ _ (by simp)]
    simp only [show k + 4 - 1 < k + 4 by omega, show k + 4 - 2 < k + 4 by omega, show k + 4 - 3 < k + 4 by omega, show k + 3 < k + 4 by omega, show k + 2 < k + 4 by omega, show k + 1 < k + 4 by omega, show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega, ↓reduceIte]
  have v0 : A078484.P7462744529974171622.a 0 = 0 := by
    unfold A078484.P7462744529974171622.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A078484.P7462744529974171622.a 1 = 1 := by
    unfold A078484.P7462744529974171622.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A078484.P7462744529974171622.a 2 = 2 := by
    unfold A078484.P7462744529974171622.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have v3 : A078484.P7462744529974171622.a 3 = 6 := by
    unfold A078484.P7462744529974171622.a
    rw [SequenceMachineLib.rec_of_lt (n := 3) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [0, 1, -2, 2] [1, -4, 4, -2] 0 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [0, 1, -2, 2] [1, -4, 4, -2] 1 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [0, 1, -2, 2] [1, -4, 4, -2] 2 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [0, 1, -2, 2] [1, -4, 4, -2] 3 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A078484.P7462744529974171622.a n = SequenceMachineLib.ogf [0, 1, -2, 2] [1, -4, 4, -2] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [0, 1, -2, 2] [1, -4, 4, -2]) [4, -4, 2] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [0, 1, -2, 2] [1, -4, 4, -2] rfl (P := (-X * (1 - 2 * X + 2 * X ^ 2))) (Q := (2 * X ^ 3 - 4 * X ^ 2 + 4 * X - 1))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A078484, hA]
