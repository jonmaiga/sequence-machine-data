import Prog.A107.A1079
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A107965: a(n) = (n+1)(n+2)^2*(n+3)^2*(n+4)(11n^4 + 110n^3 + 439n^2 + 820n + 600)/86400. -/
theorem A107965.anchor (n : ℕ) :
    (A107965 n : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) * (11 * (n : ℚ) ^ 4 + 110 * (n : ℚ) ^ 3 + 439 * (n : ℚ) ^ 2 + 820 * (n : ℚ) + 600) / 86400 := by
  have o0 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 1 = 33 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 2 = 421 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 3 = 3171 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 4 = 16954 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 5 = 71148 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 6 = 249228 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 7 = 758934 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  have o8 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 8 = 2066559 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7]
  have o9 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 9 = 5135845 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8]
  have o10 : SequenceMachineLib.ogf [1, 22, 113, 190, 113, 22, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 10 = 11828817 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9]
  simp only [A107965]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A107965.P5088560409174388502.a n : ℚ)) (fun n => (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) * (11 * (n : ℚ) ^ 4 + 110 * (n : ℚ) ^ 3 + 439 * (n : ℚ) ^ 2 + 820 * (n : ℚ) + 600) / 86400 : ℚ)) [(11 : ℚ), (-55 : ℚ), (165 : ℚ), (-330 : ℚ), (462 : ℚ), (-462 : ℚ), (330 : ℚ), (-165 : ℚ), (55 : ℚ), (-11 : ℚ), (1 : ℚ)] 11 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A107965.P5088560409174388502.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 11) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A107965.P5088560409174388502.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10] <;> norm_num
