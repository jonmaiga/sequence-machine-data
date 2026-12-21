import Prog.A281.A2815
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A281581: a(n) = (15*2^(2*n+2) + 15*2^(n+2) + 5*2^(n+3)*3^(n+1) - 24*5^(n+1))/120. -/
theorem A281581.anchor (n : ℕ) :
    (A281581 n : ℚ) = (15 * 2 ^ (2 * n + 2) + 15 * 2 ^ (n + 2) + 5 * 2 ^ (n + 3) * 3 ^ (n + 1) - 24 * 5 ^ (n + 1)) / 120 := by
  have o0 : SequenceMachineLib.ogf [1, -13, 57, -82] [1, -17, 104, -268, 240] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, -13, 57, -82] [1, -17, 104, -268, 240] 1 = 4 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, -13, 57, -82] [1, -17, 104, -268, 240] 2 = 21 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, -13, 57, -82] [1, -17, 104, -268, 240] 3 = 127 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  simp only [A281581]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A281581.P11766302957239327223.a n : ℚ)) (fun n => ((15 * 2 ^ (2 * n + 2) + 15 * 2 ^ (n + 2) + 5 * 2 ^ (n + 3) * 3 ^ (n + 1) - 24 * 5 ^ (n + 1)) / 120 : ℚ)) [(17 : ℚ), (-104 : ℚ), (268 : ℚ), (-240 : ℚ)] 4 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A281581.P11766302957239327223.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 4) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A281581.P11766302957239327223.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3] <;> norm_num
