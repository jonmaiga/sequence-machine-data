import Prog.A152.A1521
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A152110: G.f.: -2*(-2 - 11*x - 4*x^2 + x^3)/(x - 1)^4. -/
theorem A152110.anchor (n : ℕ) :
    (A152110 n : ℚ) = coeff n ((-2 * (-2 - 11 * X - 4 * X ^ 2 + X ^ 3)) * ((X - 1) ^ 4)⁻¹) := by
  have step : ∀ k, A152110.P6665379440970141223.a (k + 4) =
      4 * A152110.P6665379440970141223.a (k + 3) - 6 * A152110.P6665379440970141223.a (k + 2) + 4 * A152110.P6665379440970141223.a (k + 1) - A152110.P6665379440970141223.a k := by
    intro k
    unfold A152110.P6665379440970141223.a
    rw [SequenceMachineLib.rec_of_le (n := k + 4) _ _ (by simp)]
    simp only [show k + 4 - 1 < k + 4 by omega, show k + 4 - 2 < k + 4 by omega, show k + 4 - 3 < k + 4 by omega, show k + 4 - 4 < k + 4 by omega, show k + 3 < k + 4 by omega, show k + 2 < k + 4 by omega, show k + 1 < k + 4 by omega, show k < k + 4 by omega, show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega, ↓reduceIte]
  have v0 : A152110.P6665379440970141223.a 0 = 4 := by
    unfold A152110.P6665379440970141223.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A152110.P6665379440970141223.a 1 = 38 := by
    unfold A152110.P6665379440970141223.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A152110.P6665379440970141223.a 2 = 136 := by
    unfold A152110.P6665379440970141223.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have v3 : A152110.P6665379440970141223.a 3 = 330 := by
    unfold A152110.P6665379440970141223.a
    rw [SequenceMachineLib.rec_of_lt (n := 3) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [4, 22, 8, -2] [1, -4, 6, -4, 1] 0 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [4, 22, 8, -2] [1, -4, 6, -4, 1] 1 = 38 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [4, 22, 8, -2] [1, -4, 6, -4, 1] 2 = 136 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [4, 22, 8, -2] [1, -4, 6, -4, 1] 3 = 330 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A152110.P6665379440970141223.a n = SequenceMachineLib.ogf [4, 22, 8, -2] [1, -4, 6, -4, 1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [4, 22, 8, -2] [1, -4, 6, -4, 1]) [4, -6, 4, -1] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [4, 22, 8, -2] [1, -4, 6, -4, 1] rfl (P := (-2 * (-2 - 11 * X - 4 * X ^ 2 + X ^ 3))) (Q := ((X - 1) ^ 4))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A152110, hA]
