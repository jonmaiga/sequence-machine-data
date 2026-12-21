import Prog.A380.A3805
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A380502: a(n) = (7*n^6 - 21*n^5 + 55*n^4 - 75*n^3 + 70*n^2 - 36*n + 8)/8. -/
theorem A380502.anchor (n : ℕ) :
    (A380502 n : ℚ) = (7 * (n : ℚ) ^ 6 - 21 * (n : ℚ) ^ 5 + 55 * (n : ℚ) ^ 4 - 75 * (n : ℚ) ^ 3 + 70 * (n : ℚ) ^ 2 - 36 * (n : ℚ) + 8) / 8 := by
  have o0 : SequenceMachineLib.ogf [1, -6, 48, 118, 303, 132, 34] [1, -7, 21, -35, 35, -21, 7, -1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, -6, 48, 118, 303, 132, 34] [1, -7, 21, -35, 35, -21, 7, -1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, -6, 48, 118, 303, 132, 34] [1, -7, 21, -35, 35, -21, 7, -1] 2 = 34 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, -6, 48, 118, 303, 132, 34] [1, -7, 21, -35, 35, -21, 7, -1] 3 = 370 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, -6, 48, 118, 303, 132, 34] [1, -7, 21, -35, 35, -21, 7, -1] 4 = 2179 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, -6, 48, 118, 303, 132, 34] [1, -7, 21, -35, 35, -21, 7, -1] 5 = 8791 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, -6, 48, 118, 303, 132, 34] [1, -7, 21, -35, 35, -21, 7, -1] 6 = 27586 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  simp only [A380502]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A380502.P12071263036603944797.a n : ℚ)) (fun n => ((7 * (n : ℚ) ^ 6 - 21 * (n : ℚ) ^ 5 + 55 * (n : ℚ) ^ 4 - 75 * (n : ℚ) ^ 3 + 70 * (n : ℚ) ^ 2 - 36 * (n : ℚ) + 8) / 8 : ℚ)) [(7 : ℚ), (-21 : ℚ), (35 : ℚ), (-35 : ℚ), (21 : ℚ), (-7 : ℚ), (1 : ℚ)] 7 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A380502.P12071263036603944797.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 7) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A380502.P12071263036603944797.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6] <;> norm_num
