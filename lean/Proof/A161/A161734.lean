import Prog.A161.A1617
import Proof.Lib.LinRec

/-- A161734: a(n) = ((2+sqrt(2))*(5+sqrt(2))^n+(2-sqrt(2))*(5-sqrt(2))^n)/4 -/
theorem A161734.anchor (n : ℕ) :
    (A161734 n : ℝ) = ((2 + √2) * (5 + √2) ^ n + (2 - √2) * (5 - √2) ^ n) / 4 := by
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A161734.P17907890004486119413.a (k + 2) =
      10 * A161734.P17907890004486119413.a (k + 1) - 23 * A161734.P17907890004486119413.a k := by
    intro k
    unfold A161734.P17907890004486119413.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A161734.P17907890004486119413.a 0 = 1 := by
    unfold A161734.P17907890004486119413.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A161734.P17907890004486119413.a 1 = 6 := by
    unfold A161734.P17907890004486119413.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A161734.P17907890004486119413.a i : ℝ) = ((2 + √2) * (5 + √2) ^ ((i)) + (2 - √2) * (5 - √2) ^ ((i))) / 4 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A161734.P17907890004486119413.a i : ℝ)) (fun i => ((2 + √2) * (5 + √2) ^ ((i)) + (2 - √2) * (5 - √2) ^ ((i))) / 4) [(10 : ℝ), (-23 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((2 + √2) * (5 + √2) ^ ((m)) + (2 - √2) * (5 - √2) ^ ((m))) / 4)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A161734]
  rw [hB]
