import Prog.A162.A1627
import Proof.Lib.LinRec

/-- A162770: a(n) = ((2+sqrt(5))*(1+sqrt(5))^n + (2-sqrt(5))*(1-sqrt(5))^n)/2 -/
theorem A162770.anchor (n : ℕ) :
    (A162770 n : ℝ) = ((2 + √5) * (1 + √5) ^ n + (2 - √5) * (1 - √5) ^ n) / 2 := by
  have hs : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A162770.P15909884501773232748.a (k + 2) =
      2 * A162770.P15909884501773232748.a (k + 1) + 4 * A162770.P15909884501773232748.a k := by
    intro k
    unfold A162770.P15909884501773232748.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A162770.P15909884501773232748.a 0 = 2 := by
    unfold A162770.P15909884501773232748.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A162770.P15909884501773232748.a 1 = 7 := by
    unfold A162770.P15909884501773232748.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A162770.P15909884501773232748.a i : ℝ) = ((2 + √5) * (1 + √5) ^ ((i)) + (2 - √5) * (1 - √5) ^ ((i))) / 2 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A162770.P15909884501773232748.a i : ℝ)) (fun i => ((2 + √5) * (1 + √5) ^ ((i)) + (2 - √5) * (1 - √5) ^ ((i))) / 2) [(2 : ℝ), (4 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((2 + √5) * (1 + √5) ^ ((m)) + (2 - √5) * (1 - √5) ^ ((m))) / 2)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A162770]
  push_cast
  rw [hB]
