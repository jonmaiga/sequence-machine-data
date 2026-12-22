import Prog.A028.A0282
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A028225: Expansion of 1/((1-7x)(1-9x)(1-10x)(1-11x)). -/
theorem A028225.anchor (n : ℕ) :
    (A028225 n : ℚ) = coeff n (((1 - 7 * X) * (1 - 9 * X) * (1 - 10 * X) * (1 - 11 * X))⁻¹) := by
  have hr0 : ∀ n, A020970 n = SequenceMachineLib.ogf [1] [1, -26, 223, -630] n := fun _ => rfl
  have o0_0 : SequenceMachineLib.ogf [1] [1, -26, 223, -630] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_0 : A020970 0 = 1 := by rw [hr0]; exact o0_0
  have o0_1 : SequenceMachineLib.ogf [1] [1, -26, 223, -630] 1 = 26 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_1 : A020970 1 = 26 := by rw [hr0]; exact o0_1
  have o0_2 : SequenceMachineLib.ogf [1] [1, -26, 223, -630] 2 = 453 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_2 : A020970 2 = 453 := by rw [hr0]; exact o0_2
  have o0_3 : SequenceMachineLib.ogf [1] [1, -26, 223, -630] 3 = 6610 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_3 : A020970 3 = 6610 := by rw [hr0]; exact o0_3
  have o0_4 : SequenceMachineLib.ogf [1] [1, -26, 223, -630] 4 = 87221 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_4 : A020970 4 = 87221 := by rw [hr0]; exact o0_4
  have hr1 : ∀ n, A020971 n = SequenceMachineLib.ogf [1] [1, -27, 239, -693] n := fun _ => rfl
  have o1_0 : SequenceMachineLib.ogf [1] [1, -27, 239, -693] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_0 : A020971 0 = 1 := by rw [hr1]; exact o1_0
  have o1_1 : SequenceMachineLib.ogf [1] [1, -27, 239, -693] 1 = 27 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_1 : A020971 1 = 27 := by rw [hr1]; exact o1_1
  have o1_2 : SequenceMachineLib.ogf [1] [1, -27, 239, -693] 2 = 490 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_2 : A020971 2 = 490 := by rw [hr1]; exact o1_2
  have o1_3 : SequenceMachineLib.ogf [1] [1, -27, 239, -693] 3 = 7470 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_3 : A020971 3 = 7470 := by rw [hr1]; exact o1_3
  have o1_4 : SequenceMachineLib.ogf [1] [1, -27, 239, -693] 4 = 103291 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_4 : A020971 4 = 103291 := by rw [hr1]; exact o1_4
  have step : ∀ k, A028225.P427918353514603618.a k =
      A020971 (k + 1) - A020970 (k + 1) := by
    intro k
    unfold A028225.P427918353514603618.a 
    simp only [SequenceMachineLib.memo_apply]
    try ring
  have v0 : A028225.P427918353514603618.a 0 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have v1 : A028225.P427918353514603618.a 1 = 37 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have v2 : A028225.P427918353514603618.a 2 = 860 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have v3 : A028225.P427918353514603618.a 3 = 16070 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have o0 : SequenceMachineLib.ogf [1] [1, -37, 509, -3083, 6930] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -37, 509, -3083, 6930] 1 = 37 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -37, 509, -3083, 6930] 2 = 860 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -37, 509, -3083, 6930] 3 = 16070 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A028225.P427918353514603618.a n = SequenceMachineLib.ogf [1] [1, -37, 509, -3083, 6930] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -37, 509, -3083, 6930]) [37, -509, 3083, -6930] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 4)
      have h1 := step (m + 3)
      have h2 := step (m + 2)
      have h3 := step (m + 1)
      have h4 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4
      simp only [hr0, hr1] at h0 h1 h2 h3 h4
      have q0_1 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, -26, 223, -630] [1, -11] [1, -37, 509, -3083, 6930] rfl rfl rfl (m + 5) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega] at q0_1
      have q1_1 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, -27, 239, -693] [1, -10] [1, -37, 509, -3083, 6930] rfl rfl rfl (m + 5) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega] at q1_1
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      linear_combination (1) * h0 + (-37) * h1 + (509) * h2 + (-3083) * h3 + (6930) * h4 + (-1) * q0_1 + (1) * q1_1
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3]
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -37, 509, -3083, 6930] rfl (P := (1)) (Q := ((1 - 7 * X) * (1 - 9 * X) * (1 - 10 * X) * (1 - 11 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A028225, hA]
