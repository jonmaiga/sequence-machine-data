import Prog.A227.A2273
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A227376: G.f.: 1/(1 - x - x^2 - x^3 + x^5 + x^6 + x^7). -/
theorem A227376.anchor (n : ℕ) :
    (A227376 n : ℚ) = coeff n ((1 - X - X ^ 2 - X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7)⁻¹) := by
  have step : ∀ k, A227376.P11978753163755170615.a (k + 7) =
      A227376.P11978753163755170615.a (k + 6) + A227376.P11978753163755170615.a (k + 5) + A227376.P11978753163755170615.a (k + 4) - A227376.P11978753163755170615.a (k + 2) - A227376.P11978753163755170615.a (k + 1) - A227376.P11978753163755170615.a k := by
    intro k
    unfold A227376.P11978753163755170615.a
    rw [SequenceMachineLib.rec_of_le (n := k + 7) _ _ (by simp)]
    simp only [show k + 7 - 1 < k + 7 by omega, show k + 7 - 2 < k + 7 by omega, show k + 7 - 3 < k + 7 by omega, show k + 7 - 5 < k + 7 by omega, show k + 7 - 6 < k + 7 by omega, show k + 7 - 7 < k + 7 by omega, show k + 6 < k + 7 by omega, show k + 5 < k + 7 by omega, show k + 4 < k + 7 by omega, show k + 2 < k + 7 by omega, show k + 1 < k + 7 by omega, show k < k + 7 by omega, show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega, show k + 7 - 3 = k + 4 by omega, show k + 7 - 5 = k + 2 by omega, show k + 7 - 6 = k + 1 by omega, show k + 7 - 7 = k by omega, ↓reduceIte]
  have v0 : A227376.P11978753163755170615.a 0 = 1 := by
    unfold A227376.P11978753163755170615.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A227376.P11978753163755170615.a 1 = 1 := by
    unfold A227376.P11978753163755170615.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A227376.P11978753163755170615.a 2 = 2 := by
    unfold A227376.P11978753163755170615.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have v3 : A227376.P11978753163755170615.a 3 = 4 := by
    unfold A227376.P11978753163755170615.a
    rw [SequenceMachineLib.rec_of_lt (n := 3) _ _ (by simp)]
    rfl
  have v4 : A227376.P11978753163755170615.a 4 = 7 := by
    unfold A227376.P11978753163755170615.a
    rw [SequenceMachineLib.rec_of_lt (n := 4) _ _ (by simp)]
    rfl
  have v5 : A227376.P11978753163755170615.a 5 = 12 := by
    unfold A227376.P11978753163755170615.a
    rw [SequenceMachineLib.rec_of_lt (n := 5) _ _ (by simp)]
    rfl
  have v6 : A227376.P11978753163755170615.a 6 = 21 := by
    unfold A227376.P11978753163755170615.a
    rw [SequenceMachineLib.rec_of_lt (n := 6) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, 1, 1, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, 1, 1, 1] 1 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, 1, 1, 1] 2 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, 1, 1, 1] 3 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, 1, 1, 1] 4 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, 1, 1, 1] 5 = 12 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o6 : SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, 1, 1, 1] 6 = 21 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A227376.P11978753163755170615.a n = SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, 1, 1, 1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, 1, 1, 1]) [1, 1, 1, 0, -1, -1, -1] 7 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 7) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, o0, o1, o2, o3, o4, o5, o6] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -1, -1, -1, 0, 1, 1, 1] rfl (P := (1)) (Q := (1 - X - X ^ 2 - X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A227376, hA]
