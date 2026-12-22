import Prog.A220.A2208
import Proof.Lib.RatGF
import Proof.Lib.LinRec
import Proof.Lib.Integral

open PowerSeries

/-- A220892: G.f.: (1+8*x+22*x^2+8*x^3+x^4)/(1-x)^6. -/
theorem A220892.anchor (n : ℕ) :
    (A220892 n : ℚ) = coeff n ((1 + 8 * X + 22 * X ^ 2 + 8 * X ^ 3 + X ^ 4) * ((1 - X) ^ 6)⁻¹) := by
  have v0 : A220892.P5253584960924880092.a 0 = 1 := by
    unfold A220892.P5253584960924880092.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A220892.P5253584960924880092.a 1 = 14 := by
    unfold A220892.P5253584960924880092.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A220892.P5253584960924880092.a 2 = 91 := by
    unfold A220892.P5253584960924880092.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A220892.P5253584960924880092.a 3 = 364 := by
    unfold A220892.P5253584960924880092.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v4 : A220892.P5253584960924880092.a 4 = 1085 := by
    unfold A220892.P5253584960924880092.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v5 : A220892.P5253584960924880092.a 5 = 2666 := by
    unfold A220892.P5253584960924880092.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [1, 8, 22, 8, 1] [1, -6, 15, -20, 15, -6, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1, 8, 22, 8, 1] [1, -6, 15, -20, 15, -6, 1] 1 = 14 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1, 8, 22, 8, 1] [1, -6, 15, -20, 15, -6, 1] 2 = 91 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1, 8, 22, 8, 1] [1, -6, 15, -20, 15, -6, 1] 3 = 364 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [1, 8, 22, 8, 1] [1, -6, 15, -20, 15, -6, 1] 4 = 1085 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [1, 8, 22, 8, 1] [1, -6, 15, -20, 15, -6, 1] 5 = 2666 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A220892.P5253584960924880092.a n = (SequenceMachineLib.ogf [1, 8, 22, 8, 1] [1, -6, 15, -20, 15, -6, 1] n : ℚ) := by
    intro n
    refine SequenceProof.eq_of_lags _ (fun n => (SequenceMachineLib.ogf [1, 8, 22, 8, 1] [1, -6, 15, -20, 15, -6, 1] n : ℚ)) [(6 : ℚ), (-15 : ℚ), (20 : ℚ), (-15 : ℚ), (6 : ℚ), (-1 : ℚ)] 6 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A220892.P5253584960924880092.a
      simp only [SequenceMachineLib.memo_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      push_cast
      ring
    · beta_reduce
      rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 6) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      push_cast
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, o0, o1, o2, o3, o4, o5] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, 8, 22, 8, 1] [1, -6, 15, -20, 15, -6, 1] rfl (P := (1 + 8 * X + 22 * X ^ 2 + 8 * X ^ 3 + X ^ 4)) (Q := ((1 - X) ^ 6))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A220892, hA, SequenceProof.roundAway_intCast]
