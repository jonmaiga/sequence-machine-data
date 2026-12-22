import Prog.A161.A1617
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A161706: a(n) = (-11*n^5 + 145*n^4 - 635*n^3 + 1115*n^2 - 494*n + 120)/120. -/
theorem A161706.anchor (n : ℕ) :
    (A161706 n : ℚ) = ((-11) * (n : ℚ) ^ 5 + 145 * (n : ℚ) ^ 4 - 635 * (n : ℚ) ^ 3 + 1115 * (n : ℚ) ^ 2 - 494 * (n : ℚ) + 120) / 120 := by
  have o0 : SequenceMachineLib.ogf [1, -4, 7, -9, 15, -21] [1, -6, 15, -20, 15, -6, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, -4, 7, -9, 15, -21] [1, -6, 15, -20, 15, -6, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, -4, 7, -9, 15, -21] [1, -6, 15, -20, 15, -6, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, -4, 7, -9, 15, -21] [1, -6, 15, -20, 15, -6, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, -4, 7, -9, 15, -21] [1, -6, 15, -20, 15, -6, 1] 4 = 10 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, -4, 7, -9, 15, -21] [1, -6, 15, -20, 15, -6, 1] 5 = 20 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  simp only [A161706]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A161706.P2084620374606873092.a n : ℚ)) (fun n => (((-11) * (n : ℚ) ^ 5 + 145 * (n : ℚ) ^ 4 - 635 * (n : ℚ) ^ 3 + 1115 * (n : ℚ) ^ 2 - 494 * (n : ℚ) + 120) / 120 : ℚ)) [(6 : ℚ), (-15 : ℚ), (20 : ℚ), (-15 : ℚ), (6 : ℚ), (-1 : ℚ)] 6 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A161706.P2084620374606873092.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 6) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A161706.P2084620374606873092.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5] <;> norm_num
