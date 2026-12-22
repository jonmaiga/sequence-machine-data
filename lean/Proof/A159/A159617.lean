import Prog.A159.A1596
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A159617: G.f.: (1-x)/(1-8*x-8*x^2+8*x^3). -/
theorem A159617.anchor (n : ℕ) :
    (A159617 n : ℚ) = coeff n ((1 - X) * (1 - 8 * X - 8 * X ^ 2 + 8 * X ^ 3)⁻¹) := by
  have step : ∀ k, A159617.P8025375314088827828.a (k + 3) =
      8 * A159617.P8025375314088827828.a (k + 2) + 8 * A159617.P8025375314088827828.a (k + 1) - 8 * A159617.P8025375314088827828.a k := by
    intro k
    unfold A159617.P8025375314088827828.a
    rw [SequenceMachineLib.rec_of_le (n := k + 3) _ _ (by simp)]
    simp only [show k + 3 - 1 < k + 3 by omega, show k + 3 - 2 < k + 3 by omega, show k + 3 - 3 < k + 3 by omega, show k + 2 < k + 3 by omega, show k + 1 < k + 3 by omega, show k < k + 3 by omega, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega, ↓reduceIte]
  have v0 : A159617.P8025375314088827828.a 0 = 1 := by
    unfold A159617.P8025375314088827828.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A159617.P8025375314088827828.a 1 = 7 := by
    unfold A159617.P8025375314088827828.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A159617.P8025375314088827828.a 2 = 64 := by
    unfold A159617.P8025375314088827828.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [1, -1] [1, -8, -8, 8] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1, -1] [1, -8, -8, 8] 1 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1, -1] [1, -8, -8, 8] 2 = 64 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A159617.P8025375314088827828.a n = SequenceMachineLib.ogf [1, -1] [1, -8, -8, 8] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1, -1] [1, -8, -8, 8]) [8, 8, -8] 3 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 3) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, o0, o1, o2] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, -1] [1, -8, -8, 8] rfl (P := (1 - X)) (Q := (1 - 8 * X - 8 * X ^ 2 + 8 * X ^ 3))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A159617, hA]
