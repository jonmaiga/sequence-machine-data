import Prog.A163.A1636
import Proof.Lib.LinRec

/-- A163606: a(n) = ((3 + 2*sqrt(2))*(3 + sqrt(2))^n + (3 - 2*sqrt(2))*(3 - sqrt(2))^n)/2 -/
theorem A163606.anchor (n : ℕ) :
    (A163606 n : ℝ) = ((3 + 2 * √2) * (3 + √2) ^ n + (3 - 2 * √2) * (3 - √2) ^ n) / 2 := by
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A163606.P404356851543253425.a (k + 2) =
      6 * A163606.P404356851543253425.a (k + 1) - 7 * A163606.P404356851543253425.a k := by
    intro k
    unfold A163606.P404356851543253425.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A163606.P404356851543253425.a 0 = 3 := by
    unfold A163606.P404356851543253425.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A163606.P404356851543253425.a 1 = 13 := by
    unfold A163606.P404356851543253425.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A163606.P404356851543253425.a i : ℝ) = ((3 + 2 * √2) * (3 + √2) ^ ((i)) + (3 - 2 * √2) * (3 - √2) ^ ((i))) / 2 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A163606.P404356851543253425.a i : ℝ)) (fun i => ((3 + 2 * √2) * (3 + √2) ^ ((i)) + (3 - 2 * √2) * (3 - √2) ^ ((i))) / 2) [(6 : ℝ), (-7 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((3 + 2 * √2) * (3 + √2) ^ ((m)) + (3 - 2 * √2) * (3 - √2) ^ ((m))) / 2)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A163606]
  rw [hB]
