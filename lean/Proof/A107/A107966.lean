import Prog.A107.A1079
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A107966: a(n) = (n+1)(n+2)^3*(n+3)^2*(n+4)(5n^2 + 23n + 30)/8640. -/
theorem A107966.anchor (n : ℕ) :
    (A107966 n : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 3 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) * (5 * (n : ℚ) ^ 2 + 23 * (n : ℚ) + 30) / 8640 := by
  have o0 : SequenceMachineLib.ogf [1, 19, 75, 85, 28, 2] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, 19, 75, 85, 28, 2] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 1 = 29 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, 19, 75, 85, 28, 2] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 2 = 320 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, 19, 75, 85, 28, 2] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 3 = 2100 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, 19, 75, 85, 28, 2] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 4 = 9898 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, 19, 75, 85, 28, 2] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 5 = 37044 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, 19, 75, 85, 28, 2] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 6 = 116928 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [1, 19, 75, 85, 28, 2] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 7 = 323730 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  have o8 : SequenceMachineLib.ogf [1, 19, 75, 85, 28, 2] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 8 = 807675 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7]
  have o9 : SequenceMachineLib.ogf [1, 19, 75, 85, 28, 2] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 9 = 1851421 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8]
  simp only [A107966]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A107966.P17475095423714021030.a n : ℚ)) (fun n => (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 3 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) * (5 * (n : ℚ) ^ 2 + 23 * (n : ℚ) + 30) / 8640 : ℚ)) [(10 : ℚ), (-45 : ℚ), (120 : ℚ), (-210 : ℚ), (252 : ℚ), (-210 : ℚ), (120 : ℚ), (-45 : ℚ), (10 : ℚ), (-1 : ℚ)] 10 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A107966.P17475095423714021030.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 10) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A107966.P17475095423714021030.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9] <;> norm_num
