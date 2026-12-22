import Prog.A163.A1630
import Proof.Lib.LinRec

/-- A163071: a(n) = ((4+sqrt(5))*(3+sqrt(5))^n + (4-sqrt(5))*(3-sqrt(5))^n)/2 -/
theorem A163071.anchor (n : ℕ) :
    (A163071 n : ℝ) = ((4 + √5) * (3 + √5) ^ n + (4 - √5) * (3 - √5) ^ n) / 2 := by
  have hs : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A163071.P4994883776337802486.a (k + 2) =
      6 * A163071.P4994883776337802486.a (k + 1) - 4 * A163071.P4994883776337802486.a k := by
    intro k
    unfold A163071.P4994883776337802486.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A163071.P4994883776337802486.a 0 = 4 := by
    unfold A163071.P4994883776337802486.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A163071.P4994883776337802486.a 1 = 17 := by
    unfold A163071.P4994883776337802486.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A163071.P4994883776337802486.a i : ℝ) = ((4 + √5) * (3 + √5) ^ ((i)) + (4 - √5) * (3 - √5) ^ ((i))) / 2 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A163071.P4994883776337802486.a i : ℝ)) (fun i => ((4 + √5) * (3 + √5) ^ ((i)) + (4 - √5) * (3 - √5) ^ ((i))) / 2) [(6 : ℝ), (-4 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((4 + √5) * (3 + √5) ^ ((m)) + (4 - √5) * (3 - √5) ^ ((m))) / 2)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A163071]
  rw [hB]
