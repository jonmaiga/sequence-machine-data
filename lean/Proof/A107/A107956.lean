import Prog.A107.A1079
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A107956: a(n) = (n+1)(n+2)^2*(n+3)^2*(n+4)(5n^2 + 21n + 20)/2880. -/
theorem A107956.anchor (n : ℕ) :
    (A107956 n : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) * (5 * (n : ℚ) ^ 2 + 21 * (n : ℚ) + 20) / 2880 := by
  have o0 : SequenceMachineLib.ogf [1, 14, 34, 19, 2] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, 14, 34, 19, 2] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 1 = 23 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, 14, 34, 19, 2] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 2 = 205 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, 14, 34, 19, 2] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 3 = 1120 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, 14, 34, 19, 2] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 4 = 4508 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, 14, 34, 19, 2] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 5 = 14700 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, 14, 34, 19, 2] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 6 = 41076 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [1, 14, 34, 19, 2] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 7 = 101970 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  have o8 : SequenceMachineLib.ogf [1, 14, 34, 19, 2] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 8 = 230505 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7]
  simp only [A107956]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A107956.P18346765870670538461.a n : ℚ)) (fun n => (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) * (5 * (n : ℚ) ^ 2 + 21 * (n : ℚ) + 20) / 2880 : ℚ)) [(9 : ℚ), (-36 : ℚ), (84 : ℚ), (-126 : ℚ), (126 : ℚ), (-84 : ℚ), (36 : ℚ), (-9 : ℚ), (1 : ℚ)] 9 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A107956.P18346765870670538461.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 9) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A107956.P18346765870670538461.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7, o8] <;> norm_num
