import Prog.A164.A1645
import Proof.Lib.LinRec

/-- A164589: a(n) = ((4 + 3*sqrt(2))*(1 + 2*sqrt(2))^n + (4 - 3*sqrt(2))*(1 - 2*sqrt(2))^n)/8 -/
theorem A164589.anchor (n : ℕ) :
    (A164589 n : ℝ) = ((4 + 3 * √2) * (1 + 2 * √2) ^ n + (4 - 3 * √2) * (1 - 2 * √2) ^ n) / 8 := by
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A164589.P4856848706483471735.a (k + 2) =
      2 * A164589.P4856848706483471735.a (k + 1) + 7 * A164589.P4856848706483471735.a k := by
    intro k
    unfold A164589.P4856848706483471735.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A164589.P4856848706483471735.a 0 = 1 := by
    unfold A164589.P4856848706483471735.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A164589.P4856848706483471735.a 1 = 4 := by
    unfold A164589.P4856848706483471735.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A164589.P4856848706483471735.a i : ℝ) = ((4 + 3 * √2) * (1 + 2 * √2) ^ ((i)) + (4 - 3 * √2) * (1 - 2 * √2) ^ ((i))) / 8 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A164589.P4856848706483471735.a i : ℝ)) (fun i => ((4 + 3 * √2) * (1 + 2 * √2) ^ ((i)) + (4 - 3 * √2) * (1 - 2 * √2) ^ ((i))) / 8) [(2 : ℝ), (7 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (4 * (((4 + 3 * √2) * (1 + 2 * √2) ^ ((m)) + (4 - 3 * √2) * (1 - 2 * √2) ^ ((m))) / 8)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A164589]
  push_cast
  rw [hB]
