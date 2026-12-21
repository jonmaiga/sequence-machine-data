import Prog.A127.A1279
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A127983: a(n) = (n - 2/3)*2^n - n/2 + 3/4 - (-1)^n/12. -/
theorem A127983.anchor (n : ℕ) :
    (A127983 (n + 1) : ℚ) = ((n + 1 : ℚ) - 2 / 3) * 2 ^ (n + 1) - (n + 1 : ℚ) / 2 + 3 / 4 - ((-1)) ^ (n + 1) / 12 := by
  have o0 : SequenceMachineLib.ogf [1, 0, 0, -2] [1, -5, 7, 1, -8, 4] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, 0, 0, -2] [1, -5, 7, 1, -8, 4] 1 = 5 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, 0, 0, -2] [1, -5, 7, 1, -8, 4] 2 = 18 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, 0, 0, -2] [1, -5, 7, 1, -8, 4] 3 = 52 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, 0, 0, -2] [1, -5, 7, 1, -8, 4] 4 = 137 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  simp only [A127983, Nat.add_sub_cancel]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A127983.P10380776056115125662.a n : ℚ)) (fun n => (((n + 1 : ℚ) - 2 / 3) * 2 ^ (n + 1) - (n + 1 : ℚ) / 2 + 3 / 4 - ((-1)) ^ (n + 1) / 12 : ℚ)) [(5 : ℚ), (-7 : ℚ), (-1 : ℚ), (8 : ℚ), (-4 : ℚ)] 5 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A127983.P10380776056115125662.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 5) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A127983.P10380776056115125662.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4] <;> norm_num
