import Prog.A111.A1115
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A111586: G.f.: -x*(1+x+x^2+2*x^3+3*x^4+3*x^5+x^6-x^7-x^9)/((1+x)*(-1+2*x+x^3)). -/
theorem A111586.anchor (n : ℕ) :
    (A111586 n : ℚ) = coeff n ((-X * (1 + X + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 3 * X ^ 5 + X ^ 6 - X ^ 7 - X ^ 9)) * ((1 + X) * (-1 + 2 * X + X ^ 3))⁻¹) := by
  have step : ∀ k, A111586.P6286474755017366276.a (k + 10) =
      2 * A111586.P6286474755017366276.a (k + 9) + A111586.P6286474755017366276.a (k + 7) - 2 * (-1) ^ (k + 10 : ℕ) := by
    intro k
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_le (n := k + 10) _ _ (by simp)]
    simp only [show k + 10 - 1 < k + 10 by omega, show k + 10 - 3 < k + 10 by omega, show k + 9 < k + 10 by omega, show k + 7 < k + 10 by omega, show k + 10 - 1 = k + 9 by omega, show k + 10 - 3 = k + 7 by omega, ↓reduceIte]
  have v0 : A111586.P6286474755017366276.a 0 = 0 := by
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A111586.P6286474755017366276.a 1 = 1 := by
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A111586.P6286474755017366276.a 2 = 2 := by
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have v3 : A111586.P6286474755017366276.a 3 = 5 := by
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_lt (n := 3) _ _ (by simp)]
    rfl
  have v4 : A111586.P6286474755017366276.a 4 = 12 := by
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_lt (n := 4) _ _ (by simp)]
    rfl
  have v5 : A111586.P6286474755017366276.a 5 = 28 := by
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_lt (n := 5) _ _ (by simp)]
    rfl
  have v6 : A111586.P6286474755017366276.a 6 = 62 := by
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_lt (n := 6) _ _ (by simp)]
    rfl
  have v7 : A111586.P6286474755017366276.a 7 = 136 := by
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_lt (n := 7) _ _ (by simp)]
    rfl
  have v8 : A111586.P6286474755017366276.a 8 = 299 := by
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_lt (n := 8) _ _ (by simp)]
    rfl
  have v9 : A111586.P6286474755017366276.a 9 = 661 := by
    unfold A111586.P6286474755017366276.a
    rw [SequenceMachineLib.rec_of_lt (n := 9) _ _ (by simp)]
    rfl
  have v10 : A111586.P6286474755017366276.a 10 = 1456 := by simpa [v9, v7] using step 0
  have o0 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 0 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 1 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 2 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 3 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 4 = 12 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 5 = 28 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o6 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 6 = 62 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o7 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 7 = 136 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o8 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 8 = 299 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o9 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 9 = 661 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o10 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] 10 = 1456 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A111586.P6286474755017366276.a n = SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1]) [1, 2, 1, 1] 11 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 1)
      have h1 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega]
      try push_cast at h0 h1 ⊢
      linear_combination (1) * h0 + (1) * h1
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 11) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [0, 1, 1, 1, 2, 3, 3, 1, -1, 0, -1] [1, -1, -2, -1, -1] rfl (P := (-X * (1 + X + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 3 * X ^ 5 + X ^ 6 - X ^ 7 - X ^ 9))) (Q := ((1 + X) * (-1 + 2 * X + X ^ 3)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A111586, hA]
