import Prog.A103.A1036
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A103646: G.f.: 9*(3x+1)/(1+2x-6x^2-27x^3). -/
theorem A103646.anchor (n : ℕ) :
    (A103646 n : ℚ) = coeff n ((9 * (3 * X + 1)) * (1 + 2 * X - 6 * X ^ 2 - 27 * X ^ 3)⁻¹) := by
  have hr0 : ∀ n, A103644 n = SequenceMachineLib.ogf [1, 3] [1, 2, -6, -27] n := fun _ => rfl
  have o0_0 : SequenceMachineLib.ogf [1, 3] [1, 2, -6, -27] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_0 : A103644 0 = 1 := by rw [hr0]; exact o0_0
  have o0_1 : SequenceMachineLib.ogf [1, 3] [1, 2, -6, -27] 1 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_1 : A103644 1 = 1 := by rw [hr0]; exact o0_1
  have o0_2 : SequenceMachineLib.ogf [1, 3] [1, 2, -6, -27] 2 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_2 : A103644 2 = 4 := by rw [hr0]; exact o0_2
  have step : ∀ k, A103646.P12039972778156622063.a k =
      9 * A103644 k := by
    intro k
    unfold A103646.P12039972778156622063.a 
    simp only [SequenceMachineLib.memo_apply]
    try ring
  have v0 : A103646.P12039972778156622063.a 0 = 9 := by rw [step]; norm_num [r0_0, r0_1, r0_2]
  have v1 : A103646.P12039972778156622063.a 1 = 9 := by rw [step]; norm_num [r0_0, r0_1, r0_2]
  have v2 : A103646.P12039972778156622063.a 2 = 36 := by rw [step]; norm_num [r0_0, r0_1, r0_2]
  have o0 : SequenceMachineLib.ogf [9, 27] [1, 2, -6, -27] 0 = 9 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [9, 27] [1, 2, -6, -27] 1 = 9 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [9, 27] [1, 2, -6, -27] 2 = 36 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A103646.P12039972778156622063.a n = SequenceMachineLib.ogf [9, 27] [1, 2, -6, -27] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [9, 27] [1, 2, -6, -27]) [-2, 6, 27] 3 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 3)
      have h1 := step (m + 2)
      have h2 := step (m + 1)
      have h3 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2 h3
      simp only [hr0] at h0 h1 h2 h3
      have q0_0 := SequenceMachineLib.ogf_eq_lags_mul [1, 3] [1, 2, -6, -27] [1] [1, 2, -6, -27] rfl rfl rfl (m + 3) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega] at q0_0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      linear_combination (1) * h0 + (2) * h1 + (-6) * h2 + (-27) * h3 + (9) * q0_0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 3) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, o0, o1, o2]
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [9, 27] [1, 2, -6, -27] rfl (P := (9 * (3 * X + 1))) (Q := (1 + 2 * X - 6 * X ^ 2 - 27 * X ^ 3))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A103646, hA]
