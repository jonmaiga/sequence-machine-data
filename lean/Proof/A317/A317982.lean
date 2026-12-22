import Prog.A317.A3179
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A317982: Expansion of 14*x*(29 + 784*x + 1974*x^2 + 784*x^3 + 29*x^4) / (1 - x)^7. -/
theorem A317982.anchor (n : ℕ) (hn : 1 ≤ n) :
    (A317982 n : ℚ) = coeff n ((14 * X * (29 + 784 * X + 1974 * X ^ 2 + 784 * X ^ 3 + 29 * X ^ 4)) * ((1 - X) ^ 7)⁻¹) := by
  have v0 : A317982.P6409656463389282082.a 0 = 406 := by
    unfold A317982.P6409656463389282082.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A317982.P6409656463389282082.a 1 = 13818 := by
    unfold A317982.P6409656463389282082.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A317982.P6409656463389282082.a 2 = 115836 := by
    unfold A317982.P6409656463389282082.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A317982.P6409656463389282082.a 3 = 545860 := by
    unfold A317982.P6409656463389282082.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v4 : A317982.P6409656463389282082.a 4 = 1858290 := by
    unfold A317982.P6409656463389282082.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v5 : A317982.P6409656463389282082.a 5 = 5124126 := by
    unfold A317982.P6409656463389282082.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v6 : A317982.P6409656463389282082.a 6 = 12182968 := by
    unfold A317982.P6409656463389282082.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [406, 10976, 27636, 10976, 406] [1, -7, 21, -35, 35, -21, 7, -1] 0 = 406 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [406, 10976, 27636, 10976, 406] [1, -7, 21, -35, 35, -21, 7, -1] 1 = 13818 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [406, 10976, 27636, 10976, 406] [1, -7, 21, -35, 35, -21, 7, -1] 2 = 115836 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [406, 10976, 27636, 10976, 406] [1, -7, 21, -35, 35, -21, 7, -1] 3 = 545860 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [406, 10976, 27636, 10976, 406] [1, -7, 21, -35, 35, -21, 7, -1] 4 = 1858290 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [406, 10976, 27636, 10976, 406] [1, -7, 21, -35, 35, -21, 7, -1] 5 = 5124126 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o6 : SequenceMachineLib.ogf [406, 10976, 27636, 10976, 406] [1, -7, 21, -35, 35, -21, 7, -1] 6 = 12182968 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A317982.P6409656463389282082.a n = SequenceMachineLib.ogf [406, 10976, 27636, 10976, 406] [1, -7, 21, -35, 35, -21, 7, -1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [406, 10976, 27636, 10976, 406] [1, -7, 21, -35, 35, -21, 7, -1]) [7, -21, 35, -35, 21, -7, 1] 7 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A317982.P6409656463389282082.a
      simp only [SequenceMachineLib.memo_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      push_cast
      ring
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 7) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, o0, o1, o2, o3, o4, o5, o6] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross_shift [406, 10976, 27636, 10976, 406] [1, -7, 21, -35, 35, -21, 7, -1] rfl (P := (14 * X * (29 + 784 * X + 1974 * X ^ 2 + 784 * X ^ 3 + 29 * X ^ 4)))
    (P' := 406 + 10976 * X + 27636 * X ^ 2 + 10976 * X ^ 3 + 406 * X ^ 4) (Q := ((1 - X) ^ 7)) 1 (by simp) (by ring) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n hn
  rw [← h, A317982, hA]
