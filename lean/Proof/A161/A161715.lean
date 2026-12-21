import Prog.A161.A1617
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A161715: a(n) = (50*n^7 - 1197*n^6 + 11333*n^5 - 53655*n^4 + 132125*n^3 - 156828*n^2 + 73212*n + 5040)/5040. -/
theorem A161715.anchor (n : ℕ) :
    (A161715 n : ℚ) = (50 * (n : ℚ) ^ 7 - 1197 * (n : ℚ) ^ 6 + 11333 * (n : ℚ) ^ 5 - 53655 * (n : ℚ) ^ 4 + 132125 * (n : ℚ) ^ 3 - 156828 * (n : ℚ) ^ 2 + 73212 * (n : ℚ) + 5040) / 5040 := by
  have o0 : SequenceMachineLib.ogf [1, -6, 15, -19, 8, 18, -51, 84] [1, -8, 28, -56, 70, -56, 28, -8, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, -6, 15, -19, 8, 18, -51, 84] [1, -8, 28, -56, 70, -56, 28, -8, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, -6, 15, -19, 8, 18, -51, 84] [1, -8, 28, -56, 70, -56, 28, -8, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, -6, 15, -19, 8, 18, -51, 84] [1, -8, 28, -56, 70, -56, 28, -8, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, -6, 15, -19, 8, 18, -51, 84] [1, -8, 28, -56, 70, -56, 28, -8, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, -6, 15, -19, 8, 18, -51, 84] [1, -8, 28, -56, 70, -56, 28, -8, 1] 5 = 10 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, -6, 15, -19, 8, 18, -51, 84] [1, -8, 28, -56, 70, -56, 28, -8, 1] 6 = 15 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [1, -6, 15, -19, 8, 18, -51, 84] [1, -8, 28, -56, 70, -56, 28, -8, 1] 7 = 30 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  simp only [A161715]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A161715.P9397037345497920433.a n : ℚ)) (fun n => ((50 * (n : ℚ) ^ 7 - 1197 * (n : ℚ) ^ 6 + 11333 * (n : ℚ) ^ 5 - 53655 * (n : ℚ) ^ 4 + 132125 * (n : ℚ) ^ 3 - 156828 * (n : ℚ) ^ 2 + 73212 * (n : ℚ) + 5040) / 5040 : ℚ)) [(8 : ℚ), (-28 : ℚ), (56 : ℚ), (-70 : ℚ), (56 : ℚ), (-28 : ℚ), (8 : ℚ), (-1 : ℚ)] 8 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A161715.P9397037345497920433.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 8) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A161715.P9397037345497920433.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7] <;> norm_num
