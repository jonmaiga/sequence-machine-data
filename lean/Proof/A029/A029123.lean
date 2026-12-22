import Prog.A029.A0291
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

set_option maxHeartbeats 10000000 in
/-- A029123: Expansion of 1/((1-x)*(1-x^7)*(1-x^9)*(1-x^12)). -/
theorem A029123.anchor (n : ℕ) :
    (A029123 n : ℚ) = coeff n (((1 - X) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 12))⁻¹) := by
  have hr0 : ∀ n, A025914 n = SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] n := fun _ => rfl
  have o0_0 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_0 : A025914 0 = 1 := by rw [hr0]; exact o0_0
  have o0_1 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 1 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_1 : A025914 1 = 0 := by rw [hr0]; exact o0_1
  have o0_2 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 2 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_2 : A025914 2 = 0 := by rw [hr0]; exact o0_2
  have o0_3 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 3 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_3 : A025914 3 = 0 := by rw [hr0]; exact o0_3
  have o0_4 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 4 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_4 : A025914 4 = 0 := by rw [hr0]; exact o0_4
  have o0_5 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 5 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_5 : A025914 5 = 0 := by rw [hr0]; exact o0_5
  have o0_6 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 6 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_6 : A025914 6 = 0 := by rw [hr0]; exact o0_6
  have o0_7 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 7 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_7 : A025914 7 = 1 := by rw [hr0]; exact o0_7
  have o0_8 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 8 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_8 : A025914 8 = 0 := by rw [hr0]; exact o0_8
  have o0_9 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 9 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_9 : A025914 9 = 1 := by rw [hr0]; exact o0_9
  have o0_10 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 10 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_10 : A025914 10 = 0 := by rw [hr0]; exact o0_10
  have o0_11 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 11 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_11 : A025914 11 = 0 := by rw [hr0]; exact o0_11
  have o0_12 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 12 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_12 : A025914 12 = 1 := by rw [hr0]; exact o0_12
  have o0_13 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 13 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_13 : A025914 13 = 0 := by rw [hr0]; exact o0_13
  have o0_14 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 14 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_14 : A025914 14 = 1 := by rw [hr0]; exact o0_14
  have o0_15 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 15 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_15 : A025914 15 = 0 := by rw [hr0]; exact o0_15
  have o0_16 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 16 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_16 : A025914 16 = 1 := by rw [hr0]; exact o0_16
  have o0_17 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 17 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_17 : A025914 17 = 0 := by rw [hr0]; exact o0_17
  have o0_18 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 18 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_18 : A025914 18 = 1 := by rw [hr0]; exact o0_18
  have o0_19 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 19 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_19 : A025914 19 = 1 := by rw [hr0]; exact o0_19
  have o0_20 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 20 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_20 : A025914 20 = 0 := by rw [hr0]; exact o0_20
  have o0_21 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 21 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_21 : A025914 21 = 2 := by rw [hr0]; exact o0_21
  have o0_22 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 22 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_22 : A025914 22 = 0 := by rw [hr0]; exact o0_22
  have o0_23 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 23 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_23 : A025914 23 = 1 := by rw [hr0]; exact o0_23
  have o0_24 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 24 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_24 : A025914 24 = 1 := by rw [hr0]; exact o0_24
  have o0_25 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 25 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_25 : A025914 25 = 1 := by rw [hr0]; exact o0_25
  have o0_26 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 26 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_26 : A025914 26 = 1 := by rw [hr0]; exact o0_26
  have o0_27 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 27 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_27 : A025914 27 = 1 := by rw [hr0]; exact o0_27
  have o0_28 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] 28 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_28 : A025914 28 = 2 := by rw [hr0]; exact o0_28
  have step : ∀ k, A029123.P5153650302212498034.a (k + 1) =
      A029123.P5153650302212498034.a k + (A025914 (k + 1)) := by
    intro k
    unfold A029123.P5153650302212498034.a A029123.P5153650302212498034.f1
    simp only [SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    try ring
  have v0 : A029123.P5153650302212498034.a 0 = 1 := by
    unfold A029123.P5153650302212498034.a A029123.P5153650302212498034.f1
    simp only [SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28]
  have v1 : A029123.P5153650302212498034.a 1 = 1 := by simpa [v0, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 0
  have v2 : A029123.P5153650302212498034.a 2 = 1 := by simpa [v1, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 1
  have v3 : A029123.P5153650302212498034.a 3 = 1 := by simpa [v2, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 2
  have v4 : A029123.P5153650302212498034.a 4 = 1 := by simpa [v3, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 3
  have v5 : A029123.P5153650302212498034.a 5 = 1 := by simpa [v4, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 4
  have v6 : A029123.P5153650302212498034.a 6 = 1 := by simpa [v5, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 5
  have v7 : A029123.P5153650302212498034.a 7 = 2 := by simpa [v6, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 6
  have v8 : A029123.P5153650302212498034.a 8 = 2 := by simpa [v7, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 7
  have v9 : A029123.P5153650302212498034.a 9 = 3 := by simpa [v8, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 8
  have v10 : A029123.P5153650302212498034.a 10 = 3 := by simpa [v9, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 9
  have v11 : A029123.P5153650302212498034.a 11 = 3 := by simpa [v10, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 10
  have v12 : A029123.P5153650302212498034.a 12 = 4 := by simpa [v11, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 11
  have v13 : A029123.P5153650302212498034.a 13 = 4 := by simpa [v12, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 12
  have v14 : A029123.P5153650302212498034.a 14 = 5 := by simpa [v13, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 13
  have v15 : A029123.P5153650302212498034.a 15 = 5 := by simpa [v14, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 14
  have v16 : A029123.P5153650302212498034.a 16 = 6 := by simpa [v15, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 15
  have v17 : A029123.P5153650302212498034.a 17 = 6 := by simpa [v16, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 16
  have v18 : A029123.P5153650302212498034.a 18 = 7 := by simpa [v17, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 17
  have v19 : A029123.P5153650302212498034.a 19 = 8 := by simpa [v18, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 18
  have v20 : A029123.P5153650302212498034.a 20 = 8 := by simpa [v19, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 19
  have v21 : A029123.P5153650302212498034.a 21 = 10 := by simpa [v20, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 20
  have v22 : A029123.P5153650302212498034.a 22 = 10 := by simpa [v21, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 21
  have v23 : A029123.P5153650302212498034.a 23 = 11 := by simpa [v22, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 22
  have v24 : A029123.P5153650302212498034.a 24 = 12 := by simpa [v23, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 23
  have v25 : A029123.P5153650302212498034.a 25 = 13 := by simpa [v24, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 24
  have v26 : A029123.P5153650302212498034.a 26 = 14 := by simpa [v25, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 25
  have v27 : A029123.P5153650302212498034.a 27 = 15 := by simpa [v26, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 26
  have v28 : A029123.P5153650302212498034.a 28 = 17 := by simpa [v27, r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28] using step 27
  have o0 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 2 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 3 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 4 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 5 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o6 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 6 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o7 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 7 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o8 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 8 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o9 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 9 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o10 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 10 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o11 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 11 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o12 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 12 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o13 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 13 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o14 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 14 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o15 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 15 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o16 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 16 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o17 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 17 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o18 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 18 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o19 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 19 = 8 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o20 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 20 = 8 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o21 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 21 = 10 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o22 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 22 = 10 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o23 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 23 = 11 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o24 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 24 = 12 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o25 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 25 = 13 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o26 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 26 = 14 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o27 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 27 = 15 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o28 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] 28 = 17 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A029123.P5153650302212498034.a n = SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1]) [1, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 0, 0, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 1, -1] 29 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 28)
      have h1 := step (m + 27)
      have h2 := step (m + 26)
      have h3 := step (m + 25)
      have h4 := step (m + 24)
      have h5 := step (m + 23)
      have h6 := step (m + 22)
      have h7 := step (m + 21)
      have h8 := step (m + 20)
      have h9 := step (m + 19)
      have h10 := step (m + 18)
      have h11 := step (m + 17)
      have h12 := step (m + 16)
      have h13 := step (m + 15)
      have h14 := step (m + 14)
      have h15 := step (m + 13)
      have h16 := step (m + 12)
      have h17 := step (m + 11)
      have h18 := step (m + 10)
      have h19 := step (m + 9)
      have h20 := step (m + 8)
      have h21 := step (m + 7)
      have h22 := step (m + 6)
      have h23 := step (m + 5)
      have h24 := step (m + 4)
      have h25 := step (m + 3)
      have h26 := step (m + 2)
      have h27 := step (m + 1)
      have h28 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
      simp only [hr0] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
      have q0_0 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] [1] [1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1] rfl rfl rfl (m + 29) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 29 - 1 = m + 28 by omega, show m + 29 - 2 = m + 27 by omega, show m + 29 - 3 = m + 26 by omega, show m + 29 - 4 = m + 25 by omega, show m + 29 - 5 = m + 24 by omega, show m + 29 - 6 = m + 23 by omega, show m + 29 - 7 = m + 22 by omega, show m + 29 - 8 = m + 21 by omega, show m + 29 - 9 = m + 20 by omega, show m + 29 - 10 = m + 19 by omega, show m + 29 - 11 = m + 18 by omega, show m + 29 - 12 = m + 17 by omega, show m + 29 - 13 = m + 16 by omega, show m + 29 - 14 = m + 15 by omega, show m + 29 - 15 = m + 14 by omega, show m + 29 - 16 = m + 13 by omega, show m + 29 - 17 = m + 12 by omega, show m + 29 - 18 = m + 11 by omega, show m + 29 - 19 = m + 10 by omega, show m + 29 - 20 = m + 9 by omega, show m + 29 - 21 = m + 8 by omega, show m + 29 - 22 = m + 7 by omega, show m + 29 - 23 = m + 6 by omega, show m + 29 - 24 = m + 5 by omega, show m + 29 - 25 = m + 4 by omega, show m + 29 - 26 = m + 3 by omega, show m + 29 - 27 = m + 2 by omega, show m + 29 - 28 = m + 1 by omega] at q0_0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 29 - 1 = m + 28 by omega, show m + 29 - 2 = m + 27 by omega, show m + 29 - 3 = m + 26 by omega, show m + 29 - 4 = m + 25 by omega, show m + 29 - 5 = m + 24 by omega, show m + 29 - 6 = m + 23 by omega, show m + 29 - 7 = m + 22 by omega, show m + 29 - 8 = m + 21 by omega, show m + 29 - 9 = m + 20 by omega, show m + 29 - 10 = m + 19 by omega, show m + 29 - 11 = m + 18 by omega, show m + 29 - 12 = m + 17 by omega, show m + 29 - 13 = m + 16 by omega, show m + 29 - 14 = m + 15 by omega, show m + 29 - 15 = m + 14 by omega, show m + 29 - 16 = m + 13 by omega, show m + 29 - 17 = m + 12 by omega, show m + 29 - 18 = m + 11 by omega, show m + 29 - 19 = m + 10 by omega, show m + 29 - 20 = m + 9 by omega, show m + 29 - 21 = m + 8 by omega, show m + 29 - 22 = m + 7 by omega, show m + 29 - 23 = m + 6 by omega, show m + 29 - 24 = m + 5 by omega, show m + 29 - 25 = m + 4 by omega, show m + 29 - 26 = m + 3 by omega, show m + 29 - 27 = m + 2 by omega, show m + 29 - 28 = m + 1 by omega, show m + 29 - 29 = m by omega]
      linear_combination (1) * h0 + (-1) * h7 + (-1) * h9 + (-1) * h12 + (1) * h16 + (1) * h19 + (1) * h21 + (-1) * h28 + (1) * q0_0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 29) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 29 - 1 = m + 28 by omega, show m + 29 - 2 = m + 27 by omega, show m + 29 - 3 = m + 26 by omega, show m + 29 - 4 = m + 25 by omega, show m + 29 - 5 = m + 24 by omega, show m + 29 - 6 = m + 23 by omega, show m + 29 - 7 = m + 22 by omega, show m + 29 - 8 = m + 21 by omega, show m + 29 - 9 = m + 20 by omega, show m + 29 - 10 = m + 19 by omega, show m + 29 - 11 = m + 18 by omega, show m + 29 - 12 = m + 17 by omega, show m + 29 - 13 = m + 16 by omega, show m + 29 - 14 = m + 15 by omega, show m + 29 - 15 = m + 14 by omega, show m + 29 - 16 = m + 13 by omega, show m + 29 - 17 = m + 12 by omega, show m + 29 - 18 = m + 11 by omega, show m + 29 - 19 = m + 10 by omega, show m + 29 - 20 = m + 9 by omega, show m + 29 - 21 = m + 8 by omega, show m + 29 - 22 = m + 7 by omega, show m + 29 - 23 = m + 6 by omega, show m + 29 - 24 = m + 5 by omega, show m + 29 - 25 = m + 4 by omega, show m + 29 - 26 = m + 3 by omega, show m + 29 - 27 = m + 2 by omega, show m + 29 - 28 = m + 1 by omega, show m + 29 - 29 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28]
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1] rfl (P := (1)) (Q := ((1 - X) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 12)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A029123, hA]
