import Prog.A122.A1229
import Proof.Lib.RatGF
import Proof.Lib.LinRec
import Proof.Lib.Integral

open PowerSeries

/-- A122911: Expansion of (1+x)*(1-6*x-25*x^2)/((1+2x)(1-4x)(1+8x)(1-16x)). -/
theorem A122911.anchor (n : ℕ) :
    (A122911 n : ℚ) = coeff n (((1 + X) * (1 - 6 * X - 25 * X ^ 2)) * ((1 + 2 * X) * (1 - 4 * X) * (1 + 8 * X) * (1 - 16 * X))⁻¹) := by
  have v0 : A122911.P17480980547006842859.a 0 = 1 := by
    unfold A122911.P17480980547006842859.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A122911.P17480980547006842859.a 1 = 5 := by
    unfold A122911.P17480980547006842859.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A122911.P17480980547006842859.a 2 = 139 := by
    unfold A122911.P17480980547006842859.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A122911.P17480980547006842859.a 3 = 1645 := by
    unfold A122911.P17480980547006842859.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [1, -5, -31, -25] [1, -10, -120, 320, 1024] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1, -5, -31, -25] [1, -10, -120, 320, 1024] 1 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1, -5, -31, -25] [1, -10, -120, 320, 1024] 2 = 139 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1, -5, -31, -25] [1, -10, -120, 320, 1024] 3 = 1645 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A122911.P17480980547006842859.a n = (SequenceMachineLib.ogf [1, -5, -31, -25] [1, -10, -120, 320, 1024] n : ℚ) := by
    intro n
    refine SequenceProof.eq_of_lags _ (fun n => (SequenceMachineLib.ogf [1, -5, -31, -25] [1, -10, -120, 320, 1024] n : ℚ)) [(10 : ℚ), (120 : ℚ), (-320 : ℚ), (-1024 : ℚ)] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A122911.P17480980547006842859.a
      simp only [SequenceMachineLib.memo_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      push_cast
      ring
    · beta_reduce
      rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      push_cast
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, -5, -31, -25] [1, -10, -120, 320, 1024] rfl (P := ((1 + X) * (1 - 6 * X - 25 * X ^ 2))) (Q := ((1 + 2 * X) * (1 - 4 * X) * (1 + 8 * X) * (1 - 16 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A122911, hA, SequenceProof.roundAway_intCast]
