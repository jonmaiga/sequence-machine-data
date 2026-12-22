import Prog.A053.A0538
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

set_option maxHeartbeats 3600000 in
/-- A053805: Expansion of (1 + x)^12 / (1 - x)^13. -/
theorem A053805.anchor (n : ℕ) :
    (A053805 n : ℚ) = coeff n (((1 + X) ^ 12) * ((1 - X) ^ 13)⁻¹) := by
  have hr0 : ∀ n, A035707 n = SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] n := fun _ => rfl
  have o0_0 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_0 : A035707 0 = 1 := by rw [hr0]; exact o0_0
  have o0_1 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 1 = 24 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_1 : A035707 1 = 24 := by rw [hr0]; exact o0_1
  have o0_2 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 2 = 288 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_2 : A035707 2 = 288 := by rw [hr0]; exact o0_2
  have o0_3 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 3 = 2312 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_3 : A035707 3 = 2312 := by rw [hr0]; exact o0_3
  have o0_4 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 4 = 14016 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_4 : A035707 4 = 14016 := by rw [hr0]; exact o0_4
  have o0_5 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 5 = 68664 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_5 : A035707 5 = 68664 := by rw [hr0]; exact o0_5
  have o0_6 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 6 = 284000 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_6 : A035707 6 = 284000 := by rw [hr0]; exact o0_6
  have o0_7 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 7 = 1022760 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_7 : A035707 7 = 1022760 := by rw [hr0]; exact o0_7
  have o0_8 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 8 = 3281280 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_8 : A035707 8 = 3281280 := by rw [hr0]; exact o0_8
  have o0_9 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 9 = 9545560 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_9 : A035707 9 = 9545560 := by rw [hr0]; exact o0_9
  have o0_10 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 10 = 25534368 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_10 : A035707 10 = 25534368 := by rw [hr0]; exact o0_10
  have o0_11 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 11 = 63521352 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_11 : A035707 11 = 63521352 := by rw [hr0]; exact o0_11
  have o0_12 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 12 = 148321344 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_12 : A035707 12 = 148321344 := by rw [hr0]; exact o0_12
  have step : ∀ k, A053805.P2188720576023365537.a (k + 1) =
      A053805.P2188720576023365537.a k + (A035707 (k + 1)) := by
    intro k
    unfold A053805.P2188720576023365537.a A053805.P2188720576023365537.f1
    simp only [SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    try ring
  have v0 : A053805.P2188720576023365537.a 0 = 1 := by
    unfold A053805.P2188720576023365537.a A053805.P2188720576023365537.f1
    simp only [SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12]
  have v1 : A053805.P2188720576023365537.a 1 = 25 := by simpa [v0, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 0
  have v2 : A053805.P2188720576023365537.a 2 = 313 := by simpa [v1, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 1
  have v3 : A053805.P2188720576023365537.a 3 = 2625 := by simpa [v2, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 2
  have v4 : A053805.P2188720576023365537.a 4 = 16641 := by simpa [v3, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 3
  have v5 : A053805.P2188720576023365537.a 5 = 85305 := by simpa [v4, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 4
  have v6 : A053805.P2188720576023365537.a 6 = 369305 := by simpa [v5, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 5
  have v7 : A053805.P2188720576023365537.a 7 = 1392065 := by simpa [v6, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 6
  have v8 : A053805.P2188720576023365537.a 8 = 4673345 := by simpa [v7, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 7
  have v9 : A053805.P2188720576023365537.a 9 = 14218905 := by simpa [v8, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 8
  have v10 : A053805.P2188720576023365537.a 10 = 39753273 := by simpa [v9, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 9
  have v11 : A053805.P2188720576023365537.a 11 = 103274625 := by simpa [v10, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 10
  have v12 : A053805.P2188720576023365537.a 12 = 251595969 := by simpa [v11, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12] using step 11
  have o0 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 1 = 25 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 2 = 313 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 3 = 2625 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 4 = 16641 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 5 = 85305 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o6 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 6 = 369305 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o7 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 7 = 1392065 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o8 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 8 = 4673345 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o9 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 9 = 14218905 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o10 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 10 = 39753273 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o11 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 11 = 103274625 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o12 : SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] 12 = 251595969 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A053805.P2188720576023365537.a n = SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1]) [13, -78, 286, -715, 1287, -1716, 1716, -1287, 715, -286, 78, -13, 1] 13 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 12)
      have h1 := step (m + 11)
      have h2 := step (m + 10)
      have h3 := step (m + 9)
      have h4 := step (m + 8)
      have h5 := step (m + 7)
      have h6 := step (m + 6)
      have h7 := step (m + 5)
      have h8 := step (m + 4)
      have h9 := step (m + 3)
      have h10 := step (m + 2)
      have h11 := step (m + 1)
      have h12 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      simp only [hr0] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      have q0_0 := SequenceMachineLib.ogf_eq_lags_mul [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] [1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] rfl rfl rfl (m + 13) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega] at q0_0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      linear_combination (1) * h0 + (-12) * h1 + (66) * h2 + (-220) * h3 + (495) * h4 + (-792) * h5 + (924) * h6 + (-792) * h7 + (495) * h8 + (-220) * h9 + (66) * h10 + (-12) * h11 + (1) * h12 + (1) * q0_0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 13) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12]
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] rfl (P := ((1 + X) ^ 12)) (Q := ((1 - X) ^ 13))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A053805, hA]
