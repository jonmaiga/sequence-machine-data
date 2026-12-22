import Prog.A028.A0281
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A028190: Expansion of 1/((1-5*x)*(1-8*x)*(1-9*x)*(1-10*x)). -/
theorem A028190.anchor (n : ℕ) :
    (A028190 n : ℚ) = coeff n (((1 - 5 * X) * (1 - 8 * X) * (1 - 9 * X) * (1 - 10 * X))⁻¹) := by
  have hr0 : ∀ n, A020343 n = SequenceMachineLib.ogf [1] [1, -22, 157, -360] n := fun _ => rfl
  have o0_0 : SequenceMachineLib.ogf [1] [1, -22, 157, -360] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_0 : A020343 0 = 1 := by rw [hr0]; exact o0_0
  have o0_1 : SequenceMachineLib.ogf [1] [1, -22, 157, -360] 1 = 22 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_1 : A020343 1 = 22 := by rw [hr0]; exact o0_1
  have o0_2 : SequenceMachineLib.ogf [1] [1, -22, 157, -360] 2 = 327 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_2 : A020343 2 = 327 := by rw [hr0]; exact o0_2
  have o0_3 : SequenceMachineLib.ogf [1] [1, -22, 157, -360] 3 = 4100 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_3 : A020343 3 = 4100 := by rw [hr0]; exact o0_3
  have o0_4 : SequenceMachineLib.ogf [1] [1, -22, 157, -360] 4 = 46781 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_4 : A020343 4 = 46781 := by rw [hr0]; exact o0_4
  have hr1 : ∀ n, A020346 n = SequenceMachineLib.ogf [1] [1, -23, 170, -400] n := fun _ => rfl
  have o1_0 : SequenceMachineLib.ogf [1] [1, -23, 170, -400] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_0 : A020346 0 = 1 := by rw [hr1]; exact o1_0
  have o1_1 : SequenceMachineLib.ogf [1] [1, -23, 170, -400] 1 = 23 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_1 : A020346 1 = 23 := by rw [hr1]; exact o1_1
  have o1_2 : SequenceMachineLib.ogf [1] [1, -23, 170, -400] 2 = 359 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_2 : A020346 2 = 359 := by rw [hr1]; exact o1_2
  have o1_3 : SequenceMachineLib.ogf [1] [1, -23, 170, -400] 3 = 4747 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_3 : A020346 3 = 4747 := by rw [hr1]; exact o1_3
  have o1_4 : SequenceMachineLib.ogf [1] [1, -23, 170, -400] 4 = 57351 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_4 : A020346 4 = 57351 := by rw [hr1]; exact o1_4
  have step : ∀ k, A028190.P2992677742265475879.a k =
      A020346 (k + 1) - A020343 (k + 1) := by
    intro k
    unfold A028190.P2992677742265475879.a 
    simp only [SequenceMachineLib.memo_apply]
    try ring
  have v0 : A028190.P2992677742265475879.a 0 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have v1 : A028190.P2992677742265475879.a 1 = 32 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have v2 : A028190.P2992677742265475879.a 2 = 647 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have v3 : A028190.P2992677742265475879.a 3 = 10570 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r1_0, r1_1, r1_2, r1_3, r1_4]
  have o0 : SequenceMachineLib.ogf [1] [1, -32, 377, -1930, 3600] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -32, 377, -1930, 3600] 1 = 32 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -32, 377, -1930, 3600] 2 = 647 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -32, 377, -1930, 3600] 3 = 10570 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A028190.P2992677742265475879.a n = SequenceMachineLib.ogf [1] [1, -32, 377, -1930, 3600] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -32, 377, -1930, 3600]) [32, -377, 1930, -3600] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 4)
      have h1 := step (m + 3)
      have h2 := step (m + 2)
      have h3 := step (m + 1)
      have h4 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4
      simp only [hr0, hr1] at h0 h1 h2 h3 h4
      have q0_1 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, -22, 157, -360] [1, -10] [1, -32, 377, -1930, 3600] rfl rfl rfl (m + 5) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega] at q0_1
      have q1_1 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, -23, 170, -400] [1, -9] [1, -32, 377, -1930, 3600] rfl rfl rfl (m + 5) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega] at q1_1
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      linear_combination (1) * h0 + (-32) * h1 + (377) * h2 + (-1930) * h3 + (3600) * h4 + (-1) * q0_1 + (1) * q1_1
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3]
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -32, 377, -1930, 3600] rfl (P := (1)) (Q := ((1 - 5 * X) * (1 - 8 * X) * (1 - 9 * X) * (1 - 10 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A028190, hA]
