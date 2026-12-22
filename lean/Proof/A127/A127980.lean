import Prog.A127.A1279
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A127980: a(n) = (n + 2/3)*2^(n-1) - 1/2 - (-1)^(n-1)*(1/6). -/
theorem A127980.anchor (n : ℕ) :
    (A127980 (n + 1) : ℚ) = ((n + 1 : ℚ) + 2 / 3) * 2 ^ n - 1 / 2 - ((-1)) ^ n * (1 / 6) := by
  have o0 : SequenceMachineLib.ogf [1, 1, -3] [1, -4, 3, 4, -4] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, 1, -3] [1, -4, 3, 4, -4] 1 = 5 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, 1, -3] [1, -4, 3, 4, -4] 2 = 14 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, 1, -3] [1, -4, 3, 4, -4] 3 = 37 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  simp only [A127980, Nat.add_sub_cancel]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A127980.P10368274962870057977.a n : ℚ)) (fun n => (((n + 1 : ℚ) + 2 / 3) * 2 ^ n - 1 / 2 - ((-1)) ^ n * (1 / 6) : ℚ)) [(4 : ℚ), (-3 : ℚ), (-4 : ℚ), (4 : ℚ)] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A127980.P10368274962870057977.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A127980.P10368274962870057977.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3] <;> norm_num
