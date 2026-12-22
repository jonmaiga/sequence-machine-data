import Prog.A228.A2283
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A228364: G.f.: x^2*(x+1)^2/(x^3+x^2-1)^2. -/
theorem A228364.anchor (n : ℕ) :
    (A228364 n : ℚ) = coeff n ((X ^ 2 * (X + 1) ^ 2) * ((X ^ 3 + X ^ 2 - 1) ^ 2)⁻¹) := by
  have step : ∀ k, A228364.P514550158594810868.a (k + 6) =
      2 * A228364.P514550158594810868.a (k + 4) + 2 * A228364.P514550158594810868.a (k + 3) - A228364.P514550158594810868.a (k + 2) - 2 * A228364.P514550158594810868.a (k + 1) - A228364.P514550158594810868.a k := by
    intro k
    unfold A228364.P514550158594810868.a
    rw [SequenceMachineLib.rec_of_le (n := k + 6) _ _ (by simp)]
    simp only [show k + 6 - 2 < k + 6 by omega, show k + 6 - 3 < k + 6 by omega, show k + 6 - 4 < k + 6 by omega, show k + 6 - 5 < k + 6 by omega, show k + 6 - 6 < k + 6 by omega, show k + 4 < k + 6 by omega, show k + 3 < k + 6 by omega, show k + 2 < k + 6 by omega, show k + 1 < k + 6 by omega, show k < k + 6 by omega, show k + 6 - 2 = k + 4 by omega, show k + 6 - 3 = k + 3 by omega, show k + 6 - 4 = k + 2 by omega, show k + 6 - 5 = k + 1 by omega, show k + 6 - 6 = k by omega, ↓reduceIte]
  have v0 : A228364.P514550158594810868.a 0 = 0 := by
    unfold A228364.P514550158594810868.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A228364.P514550158594810868.a 1 = 0 := by
    unfold A228364.P514550158594810868.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A228364.P514550158594810868.a 2 = 1 := by
    unfold A228364.P514550158594810868.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have v3 : A228364.P514550158594810868.a 3 = 2 := by
    unfold A228364.P514550158594810868.a
    rw [SequenceMachineLib.rec_of_lt (n := 3) _ _ (by simp)]
    rfl
  have v4 : A228364.P514550158594810868.a 4 = 3 := by
    unfold A228364.P514550158594810868.a
    rw [SequenceMachineLib.rec_of_lt (n := 4) _ _ (by simp)]
    rfl
  have v5 : A228364.P514550158594810868.a 5 = 6 := by
    unfold A228364.P514550158594810868.a
    rw [SequenceMachineLib.rec_of_lt (n := 5) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [0, 0, 1, 2, 1] [1, 0, -2, -2, 1, 2, 1] 0 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [0, 0, 1, 2, 1] [1, 0, -2, -2, 1, 2, 1] 1 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [0, 0, 1, 2, 1] [1, 0, -2, -2, 1, 2, 1] 2 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [0, 0, 1, 2, 1] [1, 0, -2, -2, 1, 2, 1] 3 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [0, 0, 1, 2, 1] [1, 0, -2, -2, 1, 2, 1] 4 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [0, 0, 1, 2, 1] [1, 0, -2, -2, 1, 2, 1] 5 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A228364.P514550158594810868.a n = SequenceMachineLib.ogf [0, 0, 1, 2, 1] [1, 0, -2, -2, 1, 2, 1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [0, 0, 1, 2, 1] [1, 0, -2, -2, 1, 2, 1]) [0, 2, 2, -1, -2, -1] 6 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 6) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, o0, o1, o2, o3, o4, o5] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [0, 0, 1, 2, 1] [1, 0, -2, -2, 1, 2, 1] rfl (P := (X ^ 2 * (X + 1) ^ 2)) (Q := ((X ^ 3 + X ^ 2 - 1) ^ 2))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A228364, hA]
