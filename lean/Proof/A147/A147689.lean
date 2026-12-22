import Prog.A147.A1476
import Proof.Lib.LinRec

/-- A147689: a(n) = ((7 + sqrt(8))^n + (7 - sqrt(8))^n)/2 -/
theorem A147689.anchor (n : ℕ) :
    (A147689 n : ℝ) = ((7 + √8) ^ n + (7 - √8) ^ n) / 2 := by
  have hs : √(8 : ℝ) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A147689.P8397445683479709366.a (k + 2) =
      14 * A147689.P8397445683479709366.a (k + 1) - 41 * A147689.P8397445683479709366.a k := by
    intro k
    unfold A147689.P8397445683479709366.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A147689.P8397445683479709366.a 0 = 1 := by
    unfold A147689.P8397445683479709366.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A147689.P8397445683479709366.a 1 = 7 := by
    unfold A147689.P8397445683479709366.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A147689.P8397445683479709366.a i : ℝ) = ((7 + √8) ^ ((i)) + (7 - √8) ^ ((i))) / 2 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A147689.P8397445683479709366.a i : ℝ)) (fun i => ((7 + √8) ^ ((i)) + (7 - √8) ^ ((i))) / 2) [(14 : ℝ), (-41 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((7 + √8) ^ ((m)) + (7 - √8) ^ ((m))) / 2)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A147689]
  rw [hB]
