import Prog.A122.A1220
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A122010: G.f. x^2*(1-5*x)/(1-12*x+15*x^2-2*x^3). -/
theorem A122010.anchor (n : ℕ) (hn : 1 ≤ n) :
    (A122010 n : ℚ) = coeff n ((X ^ 2 * (1 - 5 * X)) * (1 - 12 * X + 15 * X ^ 2 - 2 * X ^ 3)⁻¹) := by
  have step : ∀ k, A122010.P9787334408878106347.a (k + 3) =
      12 * A122010.P9787334408878106347.a (k + 2) - 15 * A122010.P9787334408878106347.a (k + 1) + 2 * A122010.P9787334408878106347.a k := by
    intro k
    unfold A122010.P9787334408878106347.a
    rw [SequenceMachineLib.rec_of_le (n := k + 3) _ _ (by simp)]
    simp only [show k + 3 - 1 < k + 3 by omega, show k + 3 - 2 < k + 3 by omega, show k + 3 - 3 < k + 3 by omega, show k + 2 < k + 3 by omega, show k + 1 < k + 3 by omega, show k < k + 3 by omega, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega, ↓reduceIte]
  have v0 : A122010.P9787334408878106347.a 0 = 0 := by
    unfold A122010.P9787334408878106347.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A122010.P9787334408878106347.a 1 = 1 := by
    unfold A122010.P9787334408878106347.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A122010.P9787334408878106347.a 2 = 7 := by
    unfold A122010.P9787334408878106347.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [0, 1, -5] [1, -12, 15, -2] 0 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [0, 1, -5] [1, -12, 15, -2] 1 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [0, 1, -5] [1, -12, 15, -2] 2 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A122010.P9787334408878106347.a n = SequenceMachineLib.ogf [0, 1, -5] [1, -12, 15, -2] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [0, 1, -5] [1, -12, 15, -2]) [12, -15, 2] 3 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 3) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, o0, o1, o2] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross_shift [0, 1, -5] [1, -12, 15, -2] rfl (P := (X ^ 2 * (1 - 5 * X)))
    (P' := X - 5 * X ^ 2) (Q := (1 - 12 * X + 15 * X ^ 2 - 2 * X ^ 3)) 1 (by simp) (by ring) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n hn
  rw [← h, A122010, hA]
