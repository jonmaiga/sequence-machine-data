import Prog.A317.A3179
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A317981: Expansion of x*(125 + 8028*x + 42237*x^2 + 42272*x^3 + 8007*x^4 + 132*x^5 - x^6) / (1 - x)^8. -/
theorem A317981.anchor (n : ℕ) (hn : 1 ≤ n) :
    (A317981 n : ℚ) = coeff n ((X * (125 + 8028 * X + 42237 * X ^ 2 + 42272 * X ^ 3 + 8007 * X ^ 4 + 132 * X ^ 5 - X ^ 6)) * ((1 - X) ^ 8)⁻¹) := by
  have v0 : A317981.P5573603697589932580.a 0 = 125 := by
    unfold A317981.P5573603697589932580.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A317981.P5573603697589932580.a 1 = 9028 := by
    unfold A317981.P5573603697589932580.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A317981.P5573603697589932580.a 2 = 110961 := by
    unfold A317981.P5573603697589932580.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A317981.P5573603697589932580.a 3 = 684176 := by
    unfold A317981.P5573603697589932580.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v4 : A317981.P5573603697589932580.a 4 = 2871325 := by
    unfold A317981.P5573603697589932580.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v5 : A317981.P5573603697589932580.a 5 = 9402660 := by
    unfold A317981.P5573603697589932580.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v6 : A317981.P5573603697589932580.a 6 = 25872833 := by
    unfold A317981.P5573603697589932580.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v7 : A317981.P5573603697589932580.a 7 = 62572096 := by
    unfold A317981.P5573603697589932580.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 0 = 125 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 1 = 9028 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 2 = 110961 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 3 = 684176 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 4 = 2871325 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 5 = 9402660 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o6 : SequenceMachineLib.ogf [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 6 = 25872833 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o7 : SequenceMachineLib.ogf [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 7 = 62572096 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A317981.P5573603697589932580.a n = SequenceMachineLib.ogf [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1]) [8, -28, 56, -70, 56, -28, 8, -1] 8 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A317981.P5573603697589932580.a
      simp only [SequenceMachineLib.memo_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      push_cast
      ring
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 8) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7, o0, o1, o2, o3, o4, o5, o6, o7] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross_shift [125, 8028, 42237, 42272, 8007, 132, -1] [1, -8, 28, -56, 70, -56, 28, -8, 1] rfl (P := (X * (125 + 8028 * X + 42237 * X ^ 2 + 42272 * X ^ 3 + 8007 * X ^ 4 + 132 * X ^ 5 - X ^ 6)))
    (P' := 125 + 8028 * X + 42237 * X ^ 2 + 42272 * X ^ 3 + 8007 * X ^ 4 + 132 * X ^ 5 - X ^ 6) (Q := ((1 - X) ^ 8)) 1 (by simp) (by ring) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n hn
  rw [← h, A317981, hA]
