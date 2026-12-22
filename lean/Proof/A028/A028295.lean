import Prog.A028.A0282
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A028295: a(n) = n^6 - (883/60)*n^5 + (157/3)*n^4 + (2155/12)*n^3 - (4570/3)*n^2 + (42767/15)*n - 967. -/
theorem A028295.anchor (n : ℕ) :
    (A028295 (n + 6) : ℚ) = (n + 6 : ℚ) ^ 6 - 883 / 60 * (n + 6 : ℚ) ^ 5 + 157 / 3 * (n + 6 : ℚ) ^ 4 + 2155 / 12 * (n + 6 : ℚ) ^ 3 - 4570 / 3 * (n + 6 : ℚ) ^ 2 + 42767 / 15 * (n + 6 : ℚ) - 967 := by
  have o0 : SequenceMachineLib.ogf [133, 972, 33, -604, 187, 2, -3] [1, -7, 21, -35, 35, -21, 7, -1] 0 = 133 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [133, 972, 33, -604, 187, 2, -3] [1, -7, 21, -35, 35, -21, 7, -1] 1 = 1903 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [133, 972, 33, -604, 187, 2, -3] [1, -7, 21, -35, 35, -21, 7, -1] 2 = 10561 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [133, 972, 33, -604, 187, 2, -3] [1, -7, 21, -35, 35, -21, 7, -1] 3 = 38015 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [133, 972, 33, -604, 187, 2, -3] [1, -7, 21, -35, 35, -21, 7, -1] 4 = 106461 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [133, 972, 33, -604, 187, 2, -3] [1, -7, 21, -35, 35, -21, 7, -1] 5 = 252737 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [133, 972, 33, -604, 187, 2, -3] [1, -7, 21, -35, 35, -21, 7, -1] 6 = 533397 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  simp only [A028295, Nat.add_sub_cancel]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A028295.P8486819664819515104.a n : ℚ)) (fun n => ((n + 6 : ℚ) ^ 6 - 883 / 60 * (n + 6 : ℚ) ^ 5 + 157 / 3 * (n + 6 : ℚ) ^ 4 + 2155 / 12 * (n + 6 : ℚ) ^ 3 - 4570 / 3 * (n + 6 : ℚ) ^ 2 + 42767 / 15 * (n + 6 : ℚ) - 967 : ℚ)) [(7 : ℚ), (-21 : ℚ), (35 : ℚ), (-35 : ℚ), (21 : ℚ), (-7 : ℚ), (1 : ℚ)] 7 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A028295.P8486819664819515104.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 7) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A028295.P8486819664819515104.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6] <;> norm_num
