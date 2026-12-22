import Prog.A059.A0599
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A059999: a(n) = (1/6)*n^5 - (19/8)*n^4 + (51/4)*n^3 - (253/8)*n^2 + (445/12)*n - 14. -/
theorem A059999.anchor (n : ℕ) :
    (A059999 (n + 1) : ℚ) = 1 / 6 * (n + 1 : ℚ) ^ 5 - 19 / 8 * (n + 1 : ℚ) ^ 4 + 51 / 4 * (n + 1 : ℚ) ^ 3 - 253 / 8 * (n + 1 : ℚ) ^ 2 + 445 / 12 * (n + 1 : ℚ) - 14 := by
  have o0 : SequenceMachineLib.ogf [2, -9, 17, -18, 14, 14] [1, -6, 15, -20, 15, -6, 1] 0 = 2 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [2, -9, 17, -18, 14, 14] [1, -6, 15, -20, 15, -6, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [2, -9, 17, -18, 14, 14] [1, -6, 15, -20, 15, -6, 1] 2 = 5 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [2, -9, 17, -18, 14, 14] [1, -6, 15, -20, 15, -6, 1] 3 = 7 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [2, -9, 17, -18, 14, 14] [1, -6, 15, -20, 15, -6, 1] 4 = 11 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [2, -9, 17, -18, 14, 14] [1, -6, 15, -20, 15, -6, 1] 5 = 42 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  simp only [A059999, Nat.add_sub_cancel]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A059999.P4901559993715901685.a n : ℚ)) (fun n => (1 / 6 * (n + 1 : ℚ) ^ 5 - 19 / 8 * (n + 1 : ℚ) ^ 4 + 51 / 4 * (n + 1 : ℚ) ^ 3 - 253 / 8 * (n + 1 : ℚ) ^ 2 + 445 / 12 * (n + 1 : ℚ) - 14 : ℚ)) [(6 : ℚ), (-15 : ℚ), (20 : ℚ), (-15 : ℚ), (6 : ℚ), (-1 : ℚ)] 6 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A059999.P4901559993715901685.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 6) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A059999.P4901559993715901685.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5] <;> norm_num
