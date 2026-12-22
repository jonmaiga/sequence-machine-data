import Prog.A165.A1658
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A165808: Expansion of x*(403+2967*x+1047*x^2-x^3)/(1-x)^4. -/
theorem A165808.anchor (n : ℕ) (hn : 1 ≤ n) :
    (A165808 n : ℚ) = coeff n ((X * (403 + 2967 * X + 1047 * X ^ 2 - X ^ 3)) * ((1 - X) ^ 4)⁻¹) := by
  have v0 : A165808.P11081368149051131965.a 0 = 403 := by
    unfold A165808.P11081368149051131965.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A165808.P11081368149051131965.a 1 = 4579 := by
    unfold A165808.P11081368149051131965.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A165808.P11081368149051131965.a 2 = 16945 := by
    unfold A165808.P11081368149051131965.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A165808.P11081368149051131965.a 3 = 41917 := by
    unfold A165808.P11081368149051131965.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [403, 2967, 1047, -1] [1, -4, 6, -4, 1] 0 = 403 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [403, 2967, 1047, -1] [1, -4, 6, -4, 1] 1 = 4579 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [403, 2967, 1047, -1] [1, -4, 6, -4, 1] 2 = 16945 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [403, 2967, 1047, -1] [1, -4, 6, -4, 1] 3 = 41917 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A165808.P11081368149051131965.a n = SequenceMachineLib.ogf [403, 2967, 1047, -1] [1, -4, 6, -4, 1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [403, 2967, 1047, -1] [1, -4, 6, -4, 1]) [4, -6, 4, -1] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A165808.P11081368149051131965.a
      simp only [SequenceMachineLib.memo_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      push_cast
      ring
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross_shift [403, 2967, 1047, -1] [1, -4, 6, -4, 1] rfl (P := (X * (403 + 2967 * X + 1047 * X ^ 2 - X ^ 3)))
    (P' := 403 + 2967 * X + 1047 * X ^ 2 - X ^ 3) (Q := ((1 - X) ^ 4)) 1 (by simp) (by ring) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n hn
  rw [← h, A165808, hA]
