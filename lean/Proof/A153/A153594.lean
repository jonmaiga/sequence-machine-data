import Prog.A153.A1535
import Proof.Lib.LinRec

/-- A153594: a(n) = ((4 + sqrt(3))^n - (4 - sqrt(3))^n)/(2*sqrt(3)) -/
theorem A153594.anchor (n : ℕ) (hn : 1 ≤ n) :
    (A153594 n : ℝ) = ((4 + √3) ^ n - (4 - √3) ^ n) / (2 * √3) := by
  have hs : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A153594.P9367515302183602001.a (k + 2) =
      8 * A153594.P9367515302183602001.a (k + 1) - 13 * A153594.P9367515302183602001.a k := by
    intro k
    unfold A153594.P9367515302183602001.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A153594.P9367515302183602001.a 0 = 1 := by
    unfold A153594.P9367515302183602001.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A153594.P9367515302183602001.a 1 = 8 := by
    unfold A153594.P9367515302183602001.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A153594.P9367515302183602001.a i : ℝ) = ((4 + √3) ^ ((i + 1)) - (4 - √3) ^ ((i + 1))) / (2 * √3) := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A153594.P9367515302183602001.a i : ℝ)) (fun i => ((4 + √3) ^ ((i + 1)) - (4 - √3) ^ ((i + 1))) / (2 * √3)) [(8 : ℝ), (-13 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((4 + √3) ^ ((m + 1)) - (4 - √3) ^ ((m + 1))) / (2 * √3))) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A153594]
  rw [hB, Nat.sub_add_cancel hn]
