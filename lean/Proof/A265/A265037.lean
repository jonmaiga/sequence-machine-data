import Prog.A265.A2650
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A265037: G.f.: (1 + 22*x - 34*x^2 + 14*x^3)/((1 - x)^2*(1 - 6*x + 8*x^2)). -/
theorem A265037.anchor (n : ℕ) :
    (A265037 n : ℚ) = coeff n ((1 + 22 * X - 34 * X ^ 2 + 14 * X ^ 3) * ((1 - X) ^ 2 * (1 - 6 * X + 8 * X ^ 2))⁻¹) := by
  have step : ∀ k, A265037.P16345106435264009009.a (k + 4) =
      8 * A265037.P16345106435264009009.a (k + 3) - 21 * A265037.P16345106435264009009.a (k + 2) + 22 * A265037.P16345106435264009009.a (k + 1) - 8 * A265037.P16345106435264009009.a k := by
    intro k
    unfold A265037.P16345106435264009009.a
    rw [SequenceMachineLib.rec_of_le (n := k + 4) _ _ (by simp)]
    simp only [show k + 4 - 1 < k + 4 by omega, show k + 4 - 2 < k + 4 by omega, show k + 4 - 3 < k + 4 by omega, show k + 4 - 4 < k + 4 by omega, show k + 3 < k + 4 by omega, show k + 2 < k + 4 by omega, show k + 1 < k + 4 by omega, show k < k + 4 by omega, show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega, ↓reduceIte]
  have v0 : A265037.P16345106435264009009.a 0 = 1 := by
    unfold A265037.P16345106435264009009.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A265037.P16345106435264009009.a 1 = 30 := by
    unfold A265037.P16345106435264009009.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A265037.P16345106435264009009.a 2 = 185 := by
    unfold A265037.P16345106435264009009.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have v3 : A265037.P16345106435264009009.a 3 = 886 := by
    unfold A265037.P16345106435264009009.a
    rw [SequenceMachineLib.rec_of_lt (n := 3) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [1, 22, -34, 14] [1, -8, 21, -22, 8] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1, 22, -34, 14] [1, -8, 21, -22, 8] 1 = 30 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1, 22, -34, 14] [1, -8, 21, -22, 8] 2 = 185 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1, 22, -34, 14] [1, -8, 21, -22, 8] 3 = 886 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A265037.P16345106435264009009.a n = SequenceMachineLib.ogf [1, 22, -34, 14] [1, -8, 21, -22, 8] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1, 22, -34, 14] [1, -8, 21, -22, 8]) [8, -21, 22, -8] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, 22, -34, 14] [1, -8, 21, -22, 8] rfl (P := (1 + 22 * X - 34 * X ^ 2 + 14 * X ^ 3)) (Q := ((1 - X) ^ 2 * (1 - 6 * X + 8 * X ^ 2)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A265037, hA]
