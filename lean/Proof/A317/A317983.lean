import Prog.A317.A3179
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A317983: Expansion of 420*x*(1 + x)*(1 + 10*x + x^2) / (1 - x)^6. -/
theorem A317983.anchor (n : ℕ) (hn : 1 ≤ n) :
    (A317983 n : ℚ) = coeff n ((420 * X * (1 + X) * (1 + 10 * X + X ^ 2)) * ((1 - X) ^ 6)⁻¹) := by
  have v0 : A317983.P728339327642909911.a 0 = 420 := by
    unfold A317983.P728339327642909911.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A317983.P728339327642909911.a 1 = 7140 := by
    unfold A317983.P728339327642909911.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A317983.P728339327642909911.a 2 = 41160 := by
    unfold A317983.P728339327642909911.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A317983.P728339327642909911.a 3 = 148680 := by
    unfold A317983.P728339327642909911.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v4 : A317983.P728339327642909911.a 4 = 411180 := by
    unfold A317983.P728339327642909911.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v5 : A317983.P728339327642909911.a 5 = 955500 := by
    unfold A317983.P728339327642909911.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [420, 4620, 4620, 420] [1, -6, 15, -20, 15, -6, 1] 0 = 420 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [420, 4620, 4620, 420] [1, -6, 15, -20, 15, -6, 1] 1 = 7140 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [420, 4620, 4620, 420] [1, -6, 15, -20, 15, -6, 1] 2 = 41160 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [420, 4620, 4620, 420] [1, -6, 15, -20, 15, -6, 1] 3 = 148680 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [420, 4620, 4620, 420] [1, -6, 15, -20, 15, -6, 1] 4 = 411180 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [420, 4620, 4620, 420] [1, -6, 15, -20, 15, -6, 1] 5 = 955500 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A317983.P728339327642909911.a n = SequenceMachineLib.ogf [420, 4620, 4620, 420] [1, -6, 15, -20, 15, -6, 1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [420, 4620, 4620, 420] [1, -6, 15, -20, 15, -6, 1]) [6, -15, 20, -15, 6, -1] 6 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A317983.P728339327642909911.a
      simp only [SequenceMachineLib.memo_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      push_cast
      ring
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 6) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, o0, o1, o2, o3, o4, o5] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross_shift [420, 4620, 4620, 420] [1, -6, 15, -20, 15, -6, 1] rfl (P := (420 * X * (1 + X) * (1 + 10 * X + X ^ 2)))
    (P' := 420 + 4620 * X + 4620 * X ^ 2 + 420 * X ^ 3) (Q := ((1 - X) ^ 6)) 1 (by simp) (by ring) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n hn
  rw [← h, A317983, hA]
