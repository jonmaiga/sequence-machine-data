import Prog.A167.A1674
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A167418: G.f.: 1/(1 - 4*x + 5*x^2 - 100*x^3). -/
theorem A167418.anchor (n : ℕ) :
    (A167418 n : ℚ) = coeff n ((1 - 4 * X + 5 * X ^ 2 - 100 * X ^ 3)⁻¹) := by
  have step : ∀ k, A167418.P14897352866414224652.a (k + 3) =
      4 * A167418.P14897352866414224652.a (k + 2) - 5 * A167418.P14897352866414224652.a (k + 1) + 100 * A167418.P14897352866414224652.a k := by
    intro k
    unfold A167418.P14897352866414224652.a
    rw [SequenceMachineLib.rec_of_le (n := k + 3) _ _ (by simp)]
    simp only [show k + 3 - 1 < k + 3 by omega, show k + 3 - 2 < k + 3 by omega, show k + 3 - 3 < k + 3 by omega, show k + 2 < k + 3 by omega, show k + 1 < k + 3 by omega, show k < k + 3 by omega, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega, ↓reduceIte]
  have v0 : A167418.P14897352866414224652.a 0 = 1 := by
    unfold A167418.P14897352866414224652.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A167418.P14897352866414224652.a 1 = 4 := by
    unfold A167418.P14897352866414224652.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A167418.P14897352866414224652.a 2 = 11 := by
    unfold A167418.P14897352866414224652.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [1] [1, -4, 5, -100] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -4, 5, -100] 1 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -4, 5, -100] 2 = 11 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A167418.P14897352866414224652.a n = SequenceMachineLib.ogf [1] [1, -4, 5, -100] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -4, 5, -100]) [4, -5, 100] 3 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 3) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, o0, o1, o2] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -4, 5, -100] rfl (P := (1)) (Q := (1 - 4 * X + 5 * X ^ 2 - 100 * X ^ 3))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A167418, hA]
