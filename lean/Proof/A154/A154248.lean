import Prog.A154.A1542
import Proof.Lib.LinRec

/-- A154248: a(n) = ( (7 + sqrt(7))^n - (7 - sqrt(7))^n )/(2*sqrt(7)) -/
theorem A154248.anchor (n : ℕ) (hn : 1 ≤ n) :
    (A154248 n : ℝ) = ((7 + √7) ^ n - (7 - √7) ^ n) / (2 * √7) := by
  have hs : √(7 : ℝ) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A154248.P11593170440518132133.a (k + 2) =
      14 * A154248.P11593170440518132133.a (k + 1) - 42 * A154248.P11593170440518132133.a k := by
    intro k
    unfold A154248.P11593170440518132133.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A154248.P11593170440518132133.a 0 = 1 := by
    unfold A154248.P11593170440518132133.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A154248.P11593170440518132133.a 1 = 14 := by
    unfold A154248.P11593170440518132133.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A154248.P11593170440518132133.a i : ℝ) = ((7 + √7) ^ ((i + 1)) - (7 - √7) ^ ((i + 1))) / (2 * √7) := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A154248.P11593170440518132133.a i : ℝ)) (fun i => ((7 + √7) ^ ((i + 1)) - (7 - √7) ^ ((i + 1))) / (2 * √7)) [(14 : ℝ), (-42 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((7 + √7) ^ ((m + 1)) - (7 - √7) ^ ((m + 1))) / (2 * √7))) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A154248]
  rw [hB, Nat.sub_add_cancel hn]
