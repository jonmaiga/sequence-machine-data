import Prog.A028.A0280
import Proof.Lib.RatGF
import Proof.Lib.LinRec
import Proof.Lib.Integral

open PowerSeries

/-- A028069: Expansion of 1/((1-3x)(1-5x)(1-9x)(1-11x)). -/
theorem A028069.anchor (n : ℕ) :
    (A028069 n : ℚ) = coeff n (((1 - 3 * X) * (1 - 5 * X) * (1 - 9 * X) * (1 - 11 * X))⁻¹) := by
  have v0 : A028069.P14645588829537545698.a 0 = 1 := by
    unfold A028069.P14645588829537545698.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A028069.P14645588829537545698.a 1 = 28 := by
    unfold A028069.P14645588829537545698.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A028069.P14645588829537545698.a 2 = 510 := by
    unfold A028069.P14645588829537545698.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A028069.P14645588829537545698.a 3 = 7700 := by
    unfold A028069.P14645588829537545698.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [1] [1, -28, 274, -1092, 1485] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -28, 274, -1092, 1485] 1 = 28 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -28, 274, -1092, 1485] 2 = 510 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -28, 274, -1092, 1485] 3 = 7700 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A028069.P14645588829537545698.a n = (SequenceMachineLib.ogf [1] [1, -28, 274, -1092, 1485] n : ℚ) := by
    intro n
    refine SequenceProof.eq_of_lags _ (fun n => (SequenceMachineLib.ogf [1] [1, -28, 274, -1092, 1485] n : ℚ)) [(28 : ℚ), (-274 : ℚ), (1092 : ℚ), (-1485 : ℚ)] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A028069.P14645588829537545698.a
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
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -28, 274, -1092, 1485] rfl (P := (1)) (Q := ((1 - 3 * X) * (1 - 5 * X) * (1 - 9 * X) * (1 - 11 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A028069, hA, SequenceProof.roundAway_intCast]
