import Prog.A271.A2718
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A271899: a(n) = 1 + 471*n/140 + 1594*n^2/315 + 73*n^3/16 + 161*n^4/60 + 83*n^5/80 + 61*n^6/240 + n^7/28 + 11*n^8/5040. -/
theorem A271899.anchor (n : ℕ) :
    (A271899 n : ℚ) = 1 + 471 * (n : ℚ) / 140 + 1594 * (n : ℚ) ^ 2 / 315 + 73 * (n : ℚ) ^ 3 / 16 + 161 * (n : ℚ) ^ 4 / 60 + 83 * (n : ℚ) ^ 5 / 80 + 61 * (n : ℚ) ^ 6 / 240 + (n : ℚ) ^ 7 / 28 + 11 * (n : ℚ) ^ 8 / 5040 := by
  have o0 : SequenceMachineLib.ogf [1, 9, 36, 33, 9] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, 9, 36, 33, 9] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 1 = 18 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, 9, 36, 33, 9] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 2 = 162 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, 9, 36, 33, 9] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 3 = 927 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, 9, 36, 33, 9] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 4 = 3906 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, 9, 36, 33, 9] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 5 = 13248 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, 9, 36, 33, 9] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 6 = 38256 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [1, 9, 36, 33, 9] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 7 = 97614 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  have o8 : SequenceMachineLib.ogf [1, 9, 36, 33, 9] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 8 = 225819 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7]
  simp only [A271899]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A271899.P3504657520473601877.a n : ℚ)) (fun n => (1 + 471 * (n : ℚ) / 140 + 1594 * (n : ℚ) ^ 2 / 315 + 73 * (n : ℚ) ^ 3 / 16 + 161 * (n : ℚ) ^ 4 / 60 + 83 * (n : ℚ) ^ 5 / 80 + 61 * (n : ℚ) ^ 6 / 240 + (n : ℚ) ^ 7 / 28 + 11 * (n : ℚ) ^ 8 / 5040 : ℚ)) [(9 : ℚ), (-36 : ℚ), (84 : ℚ), (-126 : ℚ), (126 : ℚ), (-84 : ℚ), (36 : ℚ), (-9 : ℚ), (1 : ℚ)] 9 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A271899.P3504657520473601877.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 9) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A271899.P3504657520473601877.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7, o8] <;> norm_num
