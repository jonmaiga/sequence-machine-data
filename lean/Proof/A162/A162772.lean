import Prog.A162.A1627
import Proof.Lib.LinRec

/-- A162772: a(n) = ((2+sqrt(5))*(4+sqrt(5))^n + (2-sqrt(5))*(4-sqrt(5))^n)/2 -/
theorem A162772.anchor (n : ℕ) :
    (A162772 n : ℝ) = ((2 + √5) * (4 + √5) ^ n + (2 - √5) * (4 - √5) ^ n) / 2 := by
  have hs : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have o0 : SequenceMachineLib.ogf [2, -3] [1, -8, 11] 0 = 2 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have v0 : A162772.P15478155942486913829.a 0 = 2 := by
    unfold A162772.P15478155942486913829.a
    rw [SequenceMachineLib.memo_apply, o0]
  have o1 : SequenceMachineLib.ogf [2, -3] [1, -8, 11] 1 = 13 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have v1 : A162772.P15478155942486913829.a 1 = 13 := by
    unfold A162772.P15478155942486913829.a
    rw [SequenceMachineLib.memo_apply, o1]
  have hB : ∀ i, (A162772.P15478155942486913829.a i : ℝ) = ((2 + √5) * (4 + √5) ^ ((i)) + (2 - √5) * (4 - √5) ^ ((i))) / 2 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A162772.P15478155942486913829.a i : ℝ)) (fun i => ((2 + √5) * (4 + √5) ^ ((i)) + (2 - √5) * (4 - √5) ^ ((i))) / 2) [(8 : ℝ), (-11 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 : A162772.P15478155942486913829.a (m + 2) = 8 * A162772.P15478155942486913829.a (m + 1) + -11 * A162772.P15478155942486913829.a m := by
        unfold A162772.P15478155942486913829.a
        simp only [SequenceMachineLib.memo_apply]
        rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 2) (by simp) (by simp)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        ring
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((2 + √5) * (4 + √5) ^ ((m)) + (2 - √5) * (4 - √5) ^ ((m))) / 2)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A162772]
  rw [hB]
