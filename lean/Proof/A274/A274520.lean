import Prog.A274.A2745
import Proof.Lib.LinRec

/-- A274520: a(n) = ((1 + sqrt(7))^n - (1 - sqrt(7))^n)/sqrt(7) -/
theorem A274520.anchor (n : ℕ) :
    (A274520 n : ℝ) = ((1 + √7) ^ n - (1 - √7) ^ n) / √7 := by
  have hs : √(7 : ℝ) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A274520.P9716390320391314937.a (k + 2) =
      2 * A274520.P9716390320391314937.a (k + 1) + 6 * A274520.P9716390320391314937.a k := by
    intro k
    unfold A274520.P9716390320391314937.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A274520.P9716390320391314937.a 0 = 0 := by
    unfold A274520.P9716390320391314937.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A274520.P9716390320391314937.a 1 = 2 := by
    unfold A274520.P9716390320391314937.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A274520.P9716390320391314937.a i : ℝ) = ((1 + √7) ^ ((i)) - (1 - √7) ^ ((i))) / √7 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A274520.P9716390320391314937.a i : ℝ)) (fun i => ((1 + √7) ^ ((i)) - (1 - √7) ^ ((i))) / √7) [(2 : ℝ), (6 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((1 + √7) ^ ((m)) - (1 - √7) ^ ((m))) / √7)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A274520]
  push_cast
  rw [hB]
