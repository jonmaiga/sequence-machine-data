import Prog.A028.A0281
import Proof.Lib.RatGF
import Proof.Lib.LinRec
import Proof.Lib.Integral

open PowerSeries

/-- A028118: Expansion of 1/((1-4x)(1-5x)(1-7x)(1-11x)). -/
theorem A028118.anchor (n : ℕ) :
    (A028118 n : ℚ) = coeff n (((1 - 4 * X) * (1 - 5 * X) * (1 - 7 * X) * (1 - 11 * X))⁻¹) := by
  have v0 : A028118.P15457418953967805429.a 0 = 1 := by
    unfold A028118.P15457418953967805429.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A028118.P15457418953967805429.a 1 = 27 := by
    unfold A028118.P15457418953967805429.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A028118.P15457418953967805429.a 2 = 470 := by
    unfold A028118.P15457418953967805429.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A028118.P15457418953967805429.a 3 = 6750 := by
    unfold A028118.P15457418953967805429.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [1] [1, -27, 259, -1053, 1540] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -27, 259, -1053, 1540] 1 = 27 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -27, 259, -1053, 1540] 2 = 470 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -27, 259, -1053, 1540] 3 = 6750 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A028118.P15457418953967805429.a n = (SequenceMachineLib.ogf [1] [1, -27, 259, -1053, 1540] n : ℚ) := by
    intro n
    refine SequenceProof.eq_of_lags _ (fun n => (SequenceMachineLib.ogf [1] [1, -27, 259, -1053, 1540] n : ℚ)) [(27 : ℚ), (-259 : ℚ), (1053 : ℚ), (-1540 : ℚ)] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A028118.P15457418953967805429.a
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
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -27, 259, -1053, 1540] rfl (P := (1)) (Q := ((1 - 4 * X) * (1 - 5 * X) * (1 - 7 * X) * (1 - 11 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A028118, hA, SequenceProof.roundAway_intCast]
