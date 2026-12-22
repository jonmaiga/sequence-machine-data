import Prog.A020.A0209
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A020984: Expansion of 1/((1-9*x)*(1-11*x)*(1-12*x)). -/
theorem A020984.anchor (n : ℕ) :
    (A020984 n : ℚ) = coeff n (((1 - 9 * X) * (1 - 11 * X) * (1 - 12 * X))⁻¹) := by
  have step : ∀ k, A020984.P15929729813084616417.a (k + 2) =
      23 * A020984.P15929729813084616417.a (k + 1) - 132 * A020984.P15929729813084616417.a k + (9 ^ (k + 2 : ℕ) : ℤ) := by
    intro k
    unfold A020984.P15929729813084616417.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A020984.P15929729813084616417.a 0 = 1 := by
    unfold A020984.P15929729813084616417.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A020984.P15929729813084616417.a 1 = 32 := by
    unfold A020984.P15929729813084616417.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A020984.P15929729813084616417.a 2 = 685 := by simpa [v1, v0] using step 0
  have o0 : SequenceMachineLib.ogf [1] [1, -32, 339, -1188] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -32, 339, -1188] 1 = 32 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -32, 339, -1188] 2 = 685 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A020984.P15929729813084616417.a n = SequenceMachineLib.ogf [1] [1, -32, 339, -1188] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -32, 339, -1188]) [32, -339, 1188] 3 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 1)
      have h1 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast at h0 h1 ⊢
      linear_combination (1) * h0 + (-9) * h1
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 3) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, o0, o1, o2] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -32, 339, -1188] rfl (P := (1)) (Q := ((1 - 9 * X) * (1 - 11 * X) * (1 - 12 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A020984, hA]
