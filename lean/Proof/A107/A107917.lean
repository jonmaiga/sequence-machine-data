import Prog.A107.A1079
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A107917: a(n) = (n+1)(n+2)^2*(n+3)^3*(n+4)^2*(n+5)(n^2 + 6n + 10)/86400. -/
theorem A107917.anchor (n : ℕ) :
    (A107917 n : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 3 * ((n : ℚ) + 4) ^ 2 * ((n : ℚ) + 5) * ((n : ℚ) ^ 2 + 6 * (n : ℚ) + 10) / 86400 := by
  have o0 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 1 = 34 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 2 = 455 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 3 = 3626 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 4 = 20580 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 5 = 91728 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 6 = 340956 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 7 = 1099890 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  have o8 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 8 = 3166449 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7]
  have o9 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 9 = 8302294 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8]
  have o10 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 10 = 20131111 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9]
  have o11 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] 11 = 45677996 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10]
  simp only [A107917]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A107917.P13836133943009210790.a n : ℚ)) (fun n => (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 3 * ((n : ℚ) + 4) ^ 2 * ((n : ℚ) + 5) * ((n : ℚ) ^ 2 + 6 * (n : ℚ) + 10) / 86400 : ℚ)) [(12 : ℚ), (-66 : ℚ), (220 : ℚ), (-495 : ℚ), (792 : ℚ), (-924 : ℚ), (792 : ℚ), (-495 : ℚ), (220 : ℚ), (-66 : ℚ), (12 : ℚ), (-1 : ℚ)] 12 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A107917.P13836133943009210790.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 12) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A107917.P13836133943009210790.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11] <;> norm_num
