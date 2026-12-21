import Prog.A099.A0991
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A099197: a(n) = n^2*(2*n^8 + 120*n^6 + 1806*n^4 + 7180*n^2 + 5067)/14175. -/
theorem A099197.anchor (n : ℕ) :
    (A099197 n : ℚ) = (n : ℚ) ^ 2 * (2 * (n : ℚ) ^ 8 + 120 * (n : ℚ) ^ 6 + 1806 * (n : ℚ) ^ 4 + 7180 * (n : ℚ) ^ 2 + 5067) / 14175 := by
  have o0 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 2 = 20 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 3 = 201 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 4 = 1360 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 5 = 7001 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 6 = 29364 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 7 = 104881 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  have o8 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 8 = 329024 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7]
  have o9 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 9 = 927441 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8]
  have o10 : SequenceMachineLib.ogf [0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 10 = 2390004 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9]
  simp only [A099197]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A099197.P16550094403044198057.a n : ℚ)) (fun n => ((n : ℚ) ^ 2 * (2 * (n : ℚ) ^ 8 + 120 * (n : ℚ) ^ 6 + 1806 * (n : ℚ) ^ 4 + 7180 * (n : ℚ) ^ 2 + 5067) / 14175 : ℚ)) [(11 : ℚ), (-55 : ℚ), (165 : ℚ), (-330 : ℚ), (462 : ℚ), (-462 : ℚ), (330 : ℚ), (-165 : ℚ), (55 : ℚ), (-11 : ℚ), (1 : ℚ)] 11 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A099197.P16550094403044198057.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 11) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A099197.P16550094403044198057.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10] <;> norm_num
