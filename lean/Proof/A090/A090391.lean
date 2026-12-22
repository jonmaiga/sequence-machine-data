import Prog.A090.A0903
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A090391: a(n) = n*(n^4 + 30*n^3 + 395*n^2 + 2910*n + 11064)/120. -/
theorem A090391.anchor (n : ℕ) :
    (A090391 n : ℚ) = (n : ℚ) * ((n : ℚ) ^ 4 + 30 * (n : ℚ) ^ 3 + 395 * (n : ℚ) ^ 2 + 2910 * (n : ℚ) + 11064) / 120 := by
  have o0 : SequenceMachineLib.ogf [0, 120, -408, 534, -316, 71] [1, -6, 15, -20, 15, -6, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [0, 120, -408, 534, -316, 71] [1, -6, 15, -20, 15, -6, 1] 1 = 120 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [0, 120, -408, 534, -316, 71] [1, -6, 15, -20, 15, -6, 1] 2 = 312 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [0, 120, -408, 534, -316, 71] [1, -6, 15, -20, 15, -6, 1] 3 = 606 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [0, 120, -408, 534, -316, 71] [1, -6, 15, -20, 15, -6, 1] 4 = 1040 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [0, 120, -408, 534, -316, 71] [1, -6, 15, -20, 15, -6, 1] 5 = 1661 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  simp only [A090391]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A090391.P10981268582647827775.a n : ℚ)) (fun n => ((n : ℚ) * ((n : ℚ) ^ 4 + 30 * (n : ℚ) ^ 3 + 395 * (n : ℚ) ^ 2 + 2910 * (n : ℚ) + 11064) / 120 : ℚ)) [(6 : ℚ), (-15 : ℚ), (20 : ℚ), (-15 : ℚ), (6 : ℚ), (-1 : ℚ)] 6 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A090391.P10981268582647827775.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 6) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A090391.P10981268582647827775.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5] <;> norm_num
