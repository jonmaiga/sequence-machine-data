import Prog.A028.A0281
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A028196: Expansion of 1/((1-5x)(1-9x)(1-10x)(1-11x)). -/
theorem A028196.anchor (n : ℕ) :
    (A028196 n : ℚ) = coeff n (((1 - 5 * X) * (1 - 9 * X) * (1 - 10 * X) * (1 - 11 * X))⁻¹) := by
  have hr0 : ∀ n, A020494 n = SequenceMachineLib.ogf [1] [1, -24, 185, -450] n := fun _ => rfl
  have o0_0 : SequenceMachineLib.ogf [1] [1, -24, 185, -450] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_0 : A020494 0 = 1 := by rw [hr0]; exact o0_0
  have o0_1 : SequenceMachineLib.ogf [1] [1, -24, 185, -450] 1 = 24 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_1 : A020494 1 = 24 := by rw [hr0]; exact o0_1
  have o0_2 : SequenceMachineLib.ogf [1] [1, -24, 185, -450] 2 = 391 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_2 : A020494 2 = 391 := by rw [hr0]; exact o0_2
  have o0_3 : SequenceMachineLib.ogf [1] [1, -24, 185, -450] 3 = 5394 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_3 : A020494 3 = 5394 := by rw [hr0]; exact o0_3
  have o0_4 : SequenceMachineLib.ogf [1] [1, -24, 185, -450] 4 = 67921 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_4 : A020494 4 = 67921 := by rw [hr0]; exact o0_4
  have hr1 : ∀ n, A020499 n = SequenceMachineLib.ogf [1] [1, -25, 199, -495] n := fun _ => rfl
  have o1_0 : SequenceMachineLib.ogf [1] [1, -25, 199, -495] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_0 : A020499 0 = 1 := by rw [hr1]; exact o1_0
  have o1_1 : SequenceMachineLib.ogf [1] [1, -25, 199, -495] 1 = 25 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_1 : A020499 1 = 25 := by rw [hr1]; exact o1_1
  have o1_2 : SequenceMachineLib.ogf [1] [1, -25, 199, -495] 2 = 426 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_2 : A020499 2 = 426 := by rw [hr1]; exact o1_2
  have o1_3 : SequenceMachineLib.ogf [1] [1, -25, 199, -495] 3 = 6170 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_3 : A020499 3 = 6170 := by rw [hr1]; exact o1_3
  have o1_4 : SequenceMachineLib.ogf [1] [1, -25, 199, -495] 4 = 81851 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_4 : A020499 4 = 81851 := by rw [hr1]; exact o1_4
  have step : ∀ k, A028196.P4064375409569836312.a k =
      A020499 (k + 1) - A020494 (k + 1) := by
    intro k
    unfold A028196.P4064375409569836312.a 
    simp only [SequenceMachineLib.memo_apply]
    try ring
  have v0 : A028196.P4064375409569836312.a 0 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have v1 : A028196.P4064375409569836312.a 1 = 35 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have v2 : A028196.P4064375409569836312.a 2 = 776 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have v3 : A028196.P4064375409569836312.a 3 = 13930 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have o0 : SequenceMachineLib.ogf [1] [1, -35, 449, -2485, 4950] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -35, 449, -2485, 4950] 1 = 35 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -35, 449, -2485, 4950] 2 = 776 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -35, 449, -2485, 4950] 3 = 13930 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A028196.P4064375409569836312.a n = SequenceMachineLib.ogf [1] [1, -35, 449, -2485, 4950] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -35, 449, -2485, 4950]) [35, -449, 2485, -4950] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 4)
      have h1 := step (m + 3)
      have h2 := step (m + 2)
      have h3 := step (m + 1)
      have h4 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4
      simp only [hr0, hr1] at h0 h1 h2 h3 h4
      have q0_1 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, -24, 185, -450] [1, -11] [1, -35, 449, -2485, 4950] rfl rfl rfl (m + 5) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega] at q0_1
      have q1_1 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, -25, 199, -495] [1, -10] [1, -35, 449, -2485, 4950] rfl rfl rfl (m + 5) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega] at q1_1
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      linear_combination (1) * h0 + (-35) * h1 + (449) * h2 + (-2485) * h3 + (4950) * h4 + (-1) * q0_1 + (1) * q1_1
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3]
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -35, 449, -2485, 4950] rfl (P := (1)) (Q := ((1 - 5 * X) * (1 - 9 * X) * (1 - 10 * X) * (1 - 11 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A028196, hA]
