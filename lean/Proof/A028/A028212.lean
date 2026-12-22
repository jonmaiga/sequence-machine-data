import Prog.A028.A0282
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A028212: Expansion of 1/((1-6x)(1-8x)(1-9x)(1-12x)). -/
theorem A028212.anchor (n : ℕ) :
    (A028212 n : ℚ) = coeff n (((1 - 6 * X) * (1 - 8 * X) * (1 - 9 * X) * (1 - 12 * X))⁻¹) := by
  have v0 : A028212.P546716606322109463.a 0 = 1 := by
    unfold A028212.P546716606322109463.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A028212.P546716606322109463.a 1 = 35 := by
    unfold A028212.P546716606322109463.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A028212.P546716606322109463.a 2 = 775 := by
    unfold A028212.P546716606322109463.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A028212.P546716606322109463.a 3 = 13895 := by
    unfold A028212.P546716606322109463.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [1] [1, -35, 450, -2520, 5184] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -35, 450, -2520, 5184] 1 = 35 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -35, 450, -2520, 5184] 2 = 775 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -35, 450, -2520, 5184] 3 = 13895 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A028212.P546716606322109463.a n = SequenceMachineLib.ogf [1] [1, -35, 450, -2520, 5184] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -35, 450, -2520, 5184]) [35, -450, 2520, -5184] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A028212.P546716606322109463.a
      simp only [SequenceMachineLib.memo_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      push_cast
      ring
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -35, 450, -2520, 5184] rfl (P := (1)) (Q := ((1 - 6 * X) * (1 - 8 * X) * (1 - 9 * X) * (1 - 12 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A028212, hA]
