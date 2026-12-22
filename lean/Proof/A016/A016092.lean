import Prog.A016.A0160
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A016092: Expansion of 1/((1-8*x)*(1-9*x)*(1-11*x)*(1-12*x)). -/
theorem A016092.anchor (n : ℕ) :
    (A016092 n : ℚ) = coeff n (((1 - 8 * X) * (1 - 9 * X) * (1 - 11 * X) * (1 - 12 * X))⁻¹) := by
  have step : ∀ k, A016092.P7247468160926463278.a (k + 2) =
      23 * A016092.P7247468160926463278.a (k + 1) - 132 * A016092.P7247468160926463278.a k + (9 ^ ((k + 2 : ℕ) + 1) : ℤ) - (8 ^ ((k + 2 : ℕ) + 1) : ℤ) := by
    intro k
    unfold A016092.P7247468160926463278.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A016092.P7247468160926463278.a 0 = 1 := by
    unfold A016092.P7247468160926463278.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A016092.P7247468160926463278.a 1 = 40 := by
    unfold A016092.P7247468160926463278.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A016092.P7247468160926463278.a 2 = 1005 := by simpa [v1, v0] using step 0
  have v3 : A016092.P7247468160926463278.a 3 = 20300 := by simpa [v2, v1] using step 1
  have o0 : SequenceMachineLib.ogf [1] [1, -40, 595, -3900, 9504] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -40, 595, -3900, 9504] 1 = 40 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -40, 595, -3900, 9504] 2 = 1005 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -40, 595, -3900, 9504] 3 = 20300 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A016092.P7247468160926463278.a n = SequenceMachineLib.ogf [1] [1, -40, 595, -3900, 9504] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -40, 595, -3900, 9504]) [40, -595, 3900, -9504] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 2)
      have h1 := step (m + 1)
      have h2 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast at h0 h1 h2 ⊢
      linear_combination (1) * h0 + (-17) * h1 + (72) * h2
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -40, 595, -3900, 9504] rfl (P := (1)) (Q := ((1 - 8 * X) * (1 - 9 * X) * (1 - 11 * X) * (1 - 12 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A016092, hA]
