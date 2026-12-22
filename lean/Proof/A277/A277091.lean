import Prog.A277.A2770
import Proof.Lib.LinRec

/-- A277091: a(n) = ((1 + sqrt(15))^n - (1 - sqrt(15))^n)/sqrt(15) -/
theorem A277091.anchor (n : ℕ) :
    (A277091 n : ℝ) = ((1 + √15) ^ n - (1 - √15) ^ n) / √15 := by
  have hs : √(15 : ℝ) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A277091.P15286472454636285972.a (k + 2) =
      2 * A277091.P15286472454636285972.a (k + 1) + 14 * A277091.P15286472454636285972.a k := by
    intro k
    unfold A277091.P15286472454636285972.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A277091.P15286472454636285972.a 0 = 0 := by
    unfold A277091.P15286472454636285972.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A277091.P15286472454636285972.a 1 = 2 := by
    unfold A277091.P15286472454636285972.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A277091.P15286472454636285972.a i : ℝ) = ((1 + √15) ^ ((i)) - (1 - √15) ^ ((i))) / √15 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A277091.P15286472454636285972.a i : ℝ)) (fun i => ((1 + √15) ^ ((i)) - (1 - √15) ^ ((i))) / √15) [(2 : ℝ), (14 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((1 + √15) ^ ((m)) - (1 - √15) ^ ((m))) / √15)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A277091]
  push_cast
  rw [hB]
