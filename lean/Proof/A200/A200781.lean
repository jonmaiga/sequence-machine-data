import Prog.A200.A2007
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A200781: G.f.: 1/(1-5*x+10*x^3-5*x^4). -/
theorem A200781.anchor (n : ℕ) :
    (A200781 n : ℚ) = coeff n ((1 - 5 * X + 10 * X ^ 3 - 5 * X ^ 4)⁻¹) := by
  have step : ∀ k, A200781.P15183415105326495596.a (k + 4) =
      5 * A200781.P15183415105326495596.a (k + 3) - 10 * A200781.P15183415105326495596.a (k + 1) + 5 * A200781.P15183415105326495596.a k := by
    intro k
    unfold A200781.P15183415105326495596.a
    rw [SequenceMachineLib.rec_of_le (n := k + 4) _ _ (by simp)]
    simp only [show k + 4 - 1 < k + 4 by omega, show k + 4 - 3 < k + 4 by omega, show k + 4 - 4 < k + 4 by omega, show k + 3 < k + 4 by omega, show k + 1 < k + 4 by omega, show k < k + 4 by omega, show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega, ↓reduceIte]
  have v0 : A200781.P15183415105326495596.a 0 = 1 := by
    unfold A200781.P15183415105326495596.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A200781.P15183415105326495596.a 1 = 5 := by
    unfold A200781.P15183415105326495596.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A200781.P15183415105326495596.a 2 = 25 := by
    unfold A200781.P15183415105326495596.a
    rw [SequenceMachineLib.rec_of_lt (n := 2) _ _ (by simp)]
    rfl
  have v3 : A200781.P15183415105326495596.a 3 = 115 := by
    unfold A200781.P15183415105326495596.a
    rw [SequenceMachineLib.rec_of_lt (n := 3) _ _ (by simp)]
    rfl
  have o0 : SequenceMachineLib.ogf [1] [1, -5, 0, 10, -5] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -5, 0, 10, -5] 1 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -5, 0, 10, -5] 2 = 25 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -5, 0, 10, -5] 3 = 115 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A200781.P15183415105326495596.a n = SequenceMachineLib.ogf [1] [1, -5, 0, 10, -5] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -5, 0, 10, -5]) [5, 0, -10, 5] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast at h0 ⊢
      linear_combination (1) * h0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -5, 0, 10, -5] rfl (P := (1)) (Q := (1 - 5 * X + 10 * X ^ 3 - 5 * X ^ 4))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A200781, hA]
