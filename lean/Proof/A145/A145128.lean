import Prog.A145.A1451
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A145128: a(n) = 1 + (1200 + (634 + (225 + (85 + (15 + n)*n)*n)*n)*n)*n/720. -/
theorem A145128.anchor (n : ℕ) :
    (A145128 n : ℚ) = 1 + (1200 + (634 + (225 + (85 + (15 + (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ) / 720 := by
  have o0 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -7, 21, -35, 35, -21, 7, -1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -7, 21, -35, 35, -21, 7, -1] 1 = 4 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -7, 21, -35, 35, -21, 7, -1] 2 = 13 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -7, 21, -35, 35, -21, 7, -1] 3 = 38 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -7, 21, -35, 35, -21, 7, -1] 4 = 99 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -7, 21, -35, 35, -21, 7, -1] 5 = 231 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -7, 21, -35, 35, -21, 7, -1] 6 = 490 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  simp only [A145128]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A145128.P4625257382701398741.a n : ℚ)) (fun n => (1 + (1200 + (634 + (225 + (85 + (15 + (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ) / 720 : ℚ)) [(7 : ℚ), (-21 : ℚ), (35 : ℚ), (-35 : ℚ), (21 : ℚ), (-7 : ℚ), (1 : ℚ)] 7 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A145128.P4625257382701398741.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 7) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A145128.P4625257382701398741.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6] <;> norm_num
