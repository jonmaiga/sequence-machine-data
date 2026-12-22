import Prog.A028.A0282
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

/-- A028214: Expansion of 1/((1-6x)(1-8x)(1-10x)(1-12x)). -/
theorem A028214.anchor (n : ℕ) :
    (A028214 n : ℚ) = coeff n (((1 - 6 * X) * (1 - 8 * X) * (1 - 10 * X) * (1 - 12 * X))⁻¹) := by
  have step : ∀ k, A028214.P12842155142514489788.a (k + 2) =
      22 * A028214.P12842155142514489788.a (k + 1) - 120 * A028214.P12842155142514489788.a k + (2 ^ (k + 2 : ℕ) : ℤ) * ((4 ^ ((k + 2 : ℕ) + 1) : ℤ) - (3 ^ ((k + 2 : ℕ) + 1) : ℤ)) := by
    intro k
    unfold A028214.P12842155142514489788.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A028214.P12842155142514489788.a 0 = 1 := by
    unfold A028214.P12842155142514489788.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A028214.P12842155142514489788.a 1 = 36 := by
    unfold A028214.P12842155142514489788.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have v2 : A028214.P12842155142514489788.a 2 = 820 := by simpa [v1, v0] using step 0
  have v3 : A028214.P12842155142514489788.a 3 = 15120 := by simpa [v2, v1] using step 1
  have o0 : SequenceMachineLib.ogf [1] [1, -36, 476, -2736, 5760] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, -36, 476, -2736, 5760] 1 = 36 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, -36, 476, -2736, 5760] 2 = 820 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, -36, 476, -2736, 5760] 3 = 15120 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A028214.P12842155142514489788.a n = SequenceMachineLib.ogf [1] [1, -36, 476, -2736, 5760] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, -36, 476, -2736, 5760]) [36, -476, 2736, -5760] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 2)
      have h1 := step (m + 1)
      have h2 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast at h0 h1 h2 ⊢
      linear_combination (1) * h0 + (-14) * h1 + (48) * h2
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, o0, o1, o2, o3] <;> norm_num
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -36, 476, -2736, 5760] rfl (P := (1)) (Q := ((1 - 6 * X) * (1 - 8 * X) * (1 - 10 * X) * (1 - 12 * X)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A028214, hA]
