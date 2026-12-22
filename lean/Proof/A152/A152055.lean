import Prog.A152.A1520
import Proof.Lib.LinRec

/-- A152055: a(n) = ((8 + sqrt(3))^n + (8 - sqrt(3))^n)/2 -/
theorem A152055.anchor (n : ℕ) :
    (A152055 n : ℝ) = ((8 + √3) ^ n + (8 - √3) ^ n) / 2 := by
  have hs : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A152055.P3230418354831069794.a (k + 2) =
      16 * A152055.P3230418354831069794.a (k + 1) - 61 * A152055.P3230418354831069794.a k := by
    intro k
    unfold A152055.P3230418354831069794.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A152055.P3230418354831069794.a 0 = 1 := by
    unfold A152055.P3230418354831069794.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A152055.P3230418354831069794.a 1 = 8 := by
    unfold A152055.P3230418354831069794.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A152055.P3230418354831069794.a i : ℝ) = ((8 + √3) ^ ((i)) + (8 - √3) ^ ((i))) / 2 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A152055.P3230418354831069794.a i : ℝ)) (fun i => ((8 + √3) ^ ((i)) + (8 - √3) ^ ((i))) / 2) [(16 : ℝ), (-61 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((8 + √3) ^ ((m)) + (8 - √3) ^ ((m))) / 2)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A152055]
  rw [hB]
