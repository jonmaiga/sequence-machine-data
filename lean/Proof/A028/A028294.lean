import Prog.A028.A0282
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A028294: a(n) = n^5 - (65/6)*n^4 + (173/6)*n^3 + (148/3)*n^2 - (862/3)*n + 265. -/
theorem A028294.anchor (n : ℕ) :
    (A028294 (n + 4) : ℚ) = (n + 4 : ℚ) ^ 5 - 65 / 6 * (n + 4 : ℚ) ^ 4 + 173 / 6 * (n + 4 : ℚ) ^ 3 + 148 / 3 * (n + 4 : ℚ) ^ 2 - 862 / 3 * (n + 4 : ℚ) + 265 := by
  have o0 : SequenceMachineLib.ogf [1, 14, 176, -49, -31, 9] [1, -6, 15, -20, 15, -6, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, 14, 176, -49, -31, 9] [1, -6, 15, -20, 15, -6, 1] 1 = 20 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, 14, 176, -49, -31, 9] [1, -6, 15, -20, 15, -6, 1] 2 = 281 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, 14, 176, -49, -31, 9] [1, -6, 15, -20, 15, -6, 1] 3 = 1357 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, 14, 176, -49, -31, 9] [1, -6, 15, -20, 15, -6, 1] 4 = 4281 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, 14, 176, -49, -31, 9] [1, -6, 15, -20, 15, -6, 1] 5 = 10666 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  simp only [A028294, Nat.add_sub_cancel]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A028294.P9428534196317239825.a n : ℚ)) (fun n => ((n + 4 : ℚ) ^ 5 - 65 / 6 * (n + 4 : ℚ) ^ 4 + 173 / 6 * (n + 4 : ℚ) ^ 3 + 148 / 3 * (n + 4 : ℚ) ^ 2 - 862 / 3 * (n + 4 : ℚ) + 265 : ℚ)) [(6 : ℚ), (-15 : ℚ), (20 : ℚ), (-15 : ℚ), (6 : ℚ), (-1 : ℚ)] 6 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A028294.P9428534196317239825.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 6) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A028294.P9428534196317239825.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5] <;> norm_num
