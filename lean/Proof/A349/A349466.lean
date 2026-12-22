import Prog.A349.A3494
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A349466: Expansion of 1/((1-12*x)*(1-16*x)*(1-18*x)*(1-24*x)). -/
theorem A349466.anchor (n : ℕ) :
    (A349466 n : ℚ) = coeff n (((1 - 12 * X) * (1 - 16 * X) * (1 - 18 * X) * (1 - 24 * X))⁻¹) := by
  have v0 : A349466.P901409884523713457.a 0 = 1 := by
    unfold A349466.P901409884523713457.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A349466.P901409884523713457.a 1 = 70 := by
    unfold A349466.P901409884523713457.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A349466.P901409884523713457.a 2 = 3100 := by
    unfold A349466.P901409884523713457.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A349466.P901409884523713457.a 3 = 111160 := by
    unfold A349466.P901409884523713457.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [1] [1, -70, 1800, -20160, 82944] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -70, 1800, -20160, 82944] 1 = 70 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -70, 1800, -20160, 82944] 2 = 3100 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -70, 1800, -20160, 82944] 3 = 111160 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A349466.P901409884523713457.a n = SequenceMachineLib.ogf [1] [1, -70, 1800, -20160, 82944] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -70, 1800, -20160, 82944]) [70, -1800, 20160, -82944] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A349466.P901409884523713457.a
      simp only [SequenceMachineLib.memo_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      push_cast
      ring
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -70, 1800, -20160, 82944] rfl (P := (1)) (Q := ((1 - 12 * X) * (1 - 16 * X) * (1 - 18 * X) * (1 - 24 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A349466, hA]
