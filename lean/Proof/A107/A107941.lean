import Prog.A107.A1079
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A107941: a(n) = (n+1)(n+2)^2*(n+3)^2*(n+4)^2*(n+5)(3n^2 + 13n + 15)/43200. -/
theorem A107941.anchor (n : ℕ) :
    (A107941 n : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) ^ 2 * ((n : ℚ) + 5) * (3 * (n : ℚ) ^ 2 + 13 * (n : ℚ) + 15) / 43200 := by
  have o0 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 1 = 31 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 2 = 371 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 3 = 2646 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 4 = 13524 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 5 = 54684 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 6 = 185724 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 7 = 551034 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  have o8 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 8 = 1467609 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7]
  have o9 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 9 = 3578575 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8]
  have o10 : SequenceMachineLib.ogf [1, 20, 85, 105, 38, 3] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] 10 = 8107099 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9]
  simp only [A107941]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A107941.P9739285708695534520.a n : ℚ)) (fun n => (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) ^ 2 * ((n : ℚ) + 5) * (3 * (n : ℚ) ^ 2 + 13 * (n : ℚ) + 15) / 43200 : ℚ)) [(11 : ℚ), (-55 : ℚ), (165 : ℚ), (-330 : ℚ), (462 : ℚ), (-462 : ℚ), (330 : ℚ), (-165 : ℚ), (55 : ℚ), (-11 : ℚ), (1 : ℚ)] 11 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A107941.P9739285708695534520.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 11) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A107941.P9739285708695534520.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10] <;> norm_num
