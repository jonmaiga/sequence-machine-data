import Prog.A160.A1608
import Proof.Lib.RatGF
import Proof.Lib.LinRec
import Proof.Lib.Integral

open PowerSeries

/-- A160837: G.f.: (1+38*x+262*x^2+475*x^3+254*x^4+37*x^5+x^6)/(1-x)^7. -/
theorem A160837.anchor (n : ℕ) :
    (A160837 n : ℚ) = coeff n ((1 + 38 * X + 262 * X ^ 2 + 475 * X ^ 3 + 254 * X ^ 4 + 37 * X ^ 5 + X ^ 6) * ((1 - X) ^ 7)⁻¹) := by
  have v0 : A160837.P6506458256857455061.a 0 = 1 := by
    unfold A160837.P6506458256857455061.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A160837.P6506458256857455061.a 1 = 45 := by
    unfold A160837.P6506458256857455061.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A160837.P6506458256857455061.a 2 = 556 := by
    unfold A160837.P6506458256857455061.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A160837.P6506458256857455061.a 3 = 3457 := by
    unfold A160837.P6506458256857455061.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v4 : A160837.P6506458256857455061.a 4 = 14317 := by
    unfold A160837.P6506458256857455061.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v5 : A160837.P6506458256857455061.a 5 = 45565 := by
    unfold A160837.P6506458256857455061.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v6 : A160837.P6506458256857455061.a 6 = 120772 := by
    unfold A160837.P6506458256857455061.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [1, 38, 262, 475, 254, 37, 1] [1, -7, 21, -35, 35, -21, 7, -1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1, 38, 262, 475, 254, 37, 1] [1, -7, 21, -35, 35, -21, 7, -1] 1 = 45 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1, 38, 262, 475, 254, 37, 1] [1, -7, 21, -35, 35, -21, 7, -1] 2 = 556 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1, 38, 262, 475, 254, 37, 1] [1, -7, 21, -35, 35, -21, 7, -1] 3 = 3457 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [1, 38, 262, 475, 254, 37, 1] [1, -7, 21, -35, 35, -21, 7, -1] 4 = 14317 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [1, 38, 262, 475, 254, 37, 1] [1, -7, 21, -35, 35, -21, 7, -1] 5 = 45565 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o6 : SequenceMachineLib.ogf [1, 38, 262, 475, 254, 37, 1] [1, -7, 21, -35, 35, -21, 7, -1] 6 = 120772 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A160837.P6506458256857455061.a n = (SequenceMachineLib.ogf [1, 38, 262, 475, 254, 37, 1] [1, -7, 21, -35, 35, -21, 7, -1] n : ℚ) := by
    intro n
    refine SequenceProof.eq_of_lags _ (fun n => (SequenceMachineLib.ogf [1, 38, 262, 475, 254, 37, 1] [1, -7, 21, -35, 35, -21, 7, -1] n : ℚ)) [(7 : ℚ), (-21 : ℚ), (35 : ℚ), (-35 : ℚ), (21 : ℚ), (-7 : ℚ), (1 : ℚ)] 7 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A160837.P6506458256857455061.a
      simp only [SequenceMachineLib.memo_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      push_cast
      ring
    · beta_reduce
      rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 7) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      push_cast
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, o0, o1, o2, o3, o4, o5, o6] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, 38, 262, 475, 254, 37, 1] [1, -7, 21, -35, 35, -21, 7, -1] rfl (P := (1 + 38 * X + 262 * X ^ 2 + 475 * X ^ 3 + 254 * X ^ 4 + 37 * X ^ 5 + X ^ 6)) (Q := ((1 - X) ^ 7))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A160837, hA, SequenceProof.roundAway_intCast]
