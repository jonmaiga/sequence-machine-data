import Prog.A160.A1607
import Proof.Lib.RatGF
import Proof.Lib.LinRec
import Proof.Lib.Integral

open PowerSeries

/-- A160787: G.f.: (21+104*x+103*x^2+23*x^3+x^4)/(1-x)^5. -/
theorem A160787.anchor (n : ℕ) :
    (A160787 n : ℚ) = coeff n ((21 + 104 * X + 103 * X ^ 2 + 23 * X ^ 3 + X ^ 4) * ((1 - X) ^ 5)⁻¹) := by
  have v0 : A160787.P11173986009072225972.a 0 = 21 := by
    unfold A160787.P11173986009072225972.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A160787.P11173986009072225972.a 1 = 209 := by
    unfold A160787.P11173986009072225972.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A160787.P11173986009072225972.a 2 = 938 := by
    unfold A160787.P11173986009072225972.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A160787.P11173986009072225972.a 3 = 2833 := by
    unfold A160787.P11173986009072225972.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v4 : A160787.P11173986009072225972.a 4 = 6771 := by
    unfold A160787.P11173986009072225972.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [21, 104, 103, 23, 1] [1, -5, 10, -10, 5, -1] 0 = 21 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [21, 104, 103, 23, 1] [1, -5, 10, -10, 5, -1] 1 = 209 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [21, 104, 103, 23, 1] [1, -5, 10, -10, 5, -1] 2 = 938 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [21, 104, 103, 23, 1] [1, -5, 10, -10, 5, -1] 3 = 2833 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [21, 104, 103, 23, 1] [1, -5, 10, -10, 5, -1] 4 = 6771 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A160787.P11173986009072225972.a n = (SequenceMachineLib.ogf [21, 104, 103, 23, 1] [1, -5, 10, -10, 5, -1] n : ℚ) := by
    intro n
    refine SequenceProof.eq_of_lags _ (fun n => (SequenceMachineLib.ogf [21, 104, 103, 23, 1] [1, -5, 10, -10, 5, -1] n : ℚ)) [(5 : ℚ), (-10 : ℚ), (10 : ℚ), (-5 : ℚ), (1 : ℚ)] 5 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A160787.P11173986009072225972.a
      simp only [SequenceMachineLib.memo_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      push_cast
      ring
    · beta_reduce
      rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 5) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      push_cast
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, o0, o1, o2, o3, o4] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [21, 104, 103, 23, 1] [1, -5, 10, -10, 5, -1] rfl (P := (21 + 104 * X + 103 * X ^ 2 + 23 * X ^ 3 + X ^ 4)) (Q := ((1 - X) ^ 5))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A160787, hA, SequenceProof.roundAway_intCast]
