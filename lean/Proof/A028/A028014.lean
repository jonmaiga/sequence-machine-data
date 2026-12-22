import Prog.A028.A0280
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A028014: Expansion of 1/((1-2x)(1-7x)(1-11x)(1-12x)). -/
theorem A028014.anchor (n : ℕ) :
    (A028014 n : ℚ) = coeff n (((1 - 2 * X) * (1 - 7 * X) * (1 - 11 * X) * (1 - 12 * X))⁻¹) := by
  have hr0 : ∀ n, A020975 n = SequenceMachineLib.ogf [1] [1, -30, 293, -924] n := fun _ => rfl
  have o0_0 : SequenceMachineLib.ogf [1] [1, -30, 293, -924] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_0 : A020975 0 = 1 := by rw [hr0]; exact o0_0
  have o0_1 : SequenceMachineLib.ogf [1] [1, -30, 293, -924] 1 = 30 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_1 : A020975 1 = 30 := by rw [hr0]; exact o0_1
  have o0_2 : SequenceMachineLib.ogf [1] [1, -30, 293, -924] 2 = 607 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_2 : A020975 2 = 607 := by rw [hr0]; exact o0_2
  have o0_3 : SequenceMachineLib.ogf [1] [1, -30, 293, -924] 3 = 10344 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_3 : A020975 3 = 10344 := by rw [hr0]; exact o0_3
  have step : ∀ k, A028014.P7008320519138386544.a (k + 1) =
      A028014.P7008320519138386544.a k + (A020975 (k + 1) + A028014.P7008320519138386544.a k) := by
    intro k
    unfold A028014.P7008320519138386544.a
    rw [SequenceMachineLib.rec_of_le (n := k + 1) _ _ (by simp)]
    simp only [show k + 1 - 1 < k + 1 by omega, show k < k + 1 by omega, show k + 1 - 1 = k by omega, ↓reduceIte]
  have v0 : A028014.P7008320519138386544.a 0 = 1 := by
    unfold A028014.P7008320519138386544.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A028014.P7008320519138386544.a 1 = 32 := by simpa [v0, r0_0, r0_1, r0_2, r0_3] using step 0
  have v2 : A028014.P7008320519138386544.a 2 = 671 := by simpa [v1, r0_0, r0_1, r0_2, r0_3] using step 1
  have v3 : A028014.P7008320519138386544.a 3 = 11686 := by simpa [v2, r0_0, r0_1, r0_2, r0_3] using step 2
  have o0 : SequenceMachineLib.ogf [1] [1, -32, 353, -1510, 1848] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -32, 353, -1510, 1848] 1 = 32 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -32, 353, -1510, 1848] 2 = 671 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -32, 353, -1510, 1848] 3 = 11686 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A028014.P7008320519138386544.a n = SequenceMachineLib.ogf [1] [1, -32, 353, -1510, 1848] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -32, 353, -1510, 1848]) [32, -353, 1510, -1848] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 3)
      have h1 := step (m + 2)
      have h2 := step (m + 1)
      have h3 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2 h3
      simp only [hr0] at h0 h1 h2 h3
      have q0_0 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, -30, 293, -924] [1] [1, -30, 293, -924] rfl rfl rfl (m + 4) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega] at q0_0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      linear_combination (1) * h0 + (-30) * h1 + (293) * h2 + (-924) * h3 + (1) * q0_0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3]
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -32, 353, -1510, 1848] rfl (P := (1)) (Q := ((1 - 2 * X) * (1 - 7 * X) * (1 - 11 * X) * (1 - 12 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A028014, hA]
