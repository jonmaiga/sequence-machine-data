import Prog.A103.A1038
import Proof.Lib.RatGF
import Proof.Lib.LinRec
import Proof.Lib.Integral

open PowerSeries

/-- A103878: Expansion of x / ((1-12x)(1-15x)(1-20x)(1-30x)(1-60x)). -/
theorem A103878.anchor (n : ℕ) :
    (A103878 n : ℚ) = coeff n ((X) * ((1 - 12 * X) * (1 - 15 * X) * (1 - 20 * X) * (1 - 30 * X) * (1 - 60 * X))⁻¹) := by
  have v0 : A103878.P11328935177657858651.a 0 = 0 := by
    unfold A103878.P11328935177657858651.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v1 : A103878.P11328935177657858651.a 1 = 1 := by
    unfold A103878.P11328935177657858651.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v2 : A103878.P11328935177657858651.a 2 = 137 := by
    unfold A103878.P11328935177657858651.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v3 : A103878.P11328935177657858651.a 3 = 12019 := by
    unfold A103878.P11328935177657858651.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have v4 : A103878.P11328935177657858651.a 4 = 874853 := by
    unfold A103878.P11328935177657858651.a
    rw [SequenceMachineLib.memo_apply]
    norm_num
  have o0 : SequenceMachineLib.ogf [0, 1] [1, -137, 6750, -153000, 1620000, -6480000] 0 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [0, 1] [1, -137, 6750, -153000, 1620000, -6480000] 1 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [0, 1] [1, -137, 6750, -153000, 1620000, -6480000] 2 = 137 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [0, 1] [1, -137, 6750, -153000, 1620000, -6480000] 3 = 12019 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [0, 1] [1, -137, 6750, -153000, 1620000, -6480000] 4 = 874853 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A103878.P11328935177657858651.a n = (SequenceMachineLib.ogf [0, 1] [1, -137, 6750, -153000, 1620000, -6480000] n : ℚ) := by
    intro n
    refine SequenceProof.eq_of_lags _ (fun n => (SequenceMachineLib.ogf [0, 1] [1, -137, 6750, -153000, 1620000, -6480000] n : ℚ)) [(137 : ℚ), (-6750 : ℚ), (153000 : ℚ), (-1620000 : ℚ), (6480000 : ℚ)] 5 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · unfold A103878.P11328935177657858651.a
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
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [0, 1] [1, -137, 6750, -153000, 1620000, -6480000] rfl (P := (X)) (Q := ((1 - 12 * X) * (1 - 15 * X) * (1 - 20 * X) * (1 - 30 * X) * (1 - 60 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A103878, hA, SequenceProof.roundAway_intCast]
