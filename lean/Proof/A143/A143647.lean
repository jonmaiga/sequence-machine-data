import Prog.A143.A1436
import Proof.Lib.LinRec

/-- A143647: a(n) = ((5 + sqrt(3))^n + (5 - sqrt(3))^n)/2 -/
theorem A143647.anchor (n : ℕ) :
    (A143647 n : ℝ) = ((5 + √3) ^ n + (5 - √3) ^ n) / 2 := by
  have hs : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A143647.P14834715568352761673.a (k + 2) =
      10 * A143647.P14834715568352761673.a (k + 1) - 22 * A143647.P14834715568352761673.a k := by
    intro k
    unfold A143647.P14834715568352761673.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A143647.P14834715568352761673.a 0 = 1 := by
    unfold A143647.P14834715568352761673.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A143647.P14834715568352761673.a 1 = 5 := by
    unfold A143647.P14834715568352761673.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A143647.P14834715568352761673.a i : ℝ) = ((5 + √3) ^ ((i)) + (5 - √3) ^ ((i))) / 2 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A143647.P14834715568352761673.a i : ℝ)) (fun i => ((5 + √3) ^ ((i)) + (5 - √3) ^ ((i))) / 2) [(10 : ℝ), (-22 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((5 + √3) ^ ((m)) + (5 - √3) ^ ((m))) / 2)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A143647]
  rw [hB]
