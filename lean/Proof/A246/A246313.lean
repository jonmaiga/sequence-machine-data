import Prog.A246.A2463
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A246313: G.f.: (-1+6*x)/(1-3*x-2*x^2). -/
theorem A246313.anchor (n : ℕ) :
    (A246313 n : ℚ) = coeff n ((-1 + 6 * X) * (1 - 3 * X - 2 * X ^ 2)⁻¹) := by
  have step : ∀ k, A246313.P17421018869796444675.a (k + 2) =
      3 * A246313.P17421018869796444675.a (k + 1) + 2 * A246313.P17421018869796444675.a k := by
    intro k
    unfold A246313.P17421018869796444675.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A246313.P17421018869796444675.a 0 = -1 := by
    unfold A246313.P17421018869796444675.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A246313.P17421018869796444675.a 1 = 3 := by
    unfold A246313.P17421018869796444675.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [-1, 6] [1, -3, -2] 0 = -1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [-1, 6] [1, -3, -2] 1 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A246313.P17421018869796444675.a n = SequenceMachineLib.ogf [-1, 6] [1, -3, -2] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [-1, 6] [1, -3, -2]) [3, 2] 2 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 2) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, o0, o1] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [-1, 6] [1, -3, -2] rfl (P := (-1 + 6 * X)) (Q := (1 - 3 * X - 2 * X ^ 2))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A246313, hA]
