import Prog.A107.A1079
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A107968: a(n) = (n+1)*(n+2)^3*(n+3)^2*(n+4)*(3n+5)/1440. -/
theorem A107968.anchor (n : ℕ) :
    (A107968 n : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 3 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) * (3 * (n : ℚ) + 5) / 1440 := by
  have o0 : SequenceMachineLib.ogf [1, 15, 40, 25, 3] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, 15, 40, 25, 3] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 1 = 24 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, 15, 40, 25, 3] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 2 = 220 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, 15, 40, 25, 3] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 3 = 1225 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, 15, 40, 25, 3] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 4 = 4998 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, 15, 40, 25, 3] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 5 = 16464 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, 15, 40, 25, 3] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 6 = 46368 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [1, 15, 40, 25, 3] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 7 = 115830 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  have o8 : SequenceMachineLib.ogf [1, 15, 40, 25, 3] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] 8 = 263175 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7]
  simp only [A107968]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A107968.P17219929968741639509.a n : ℚ)) (fun n => (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 3 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) * (3 * (n : ℚ) + 5) / 1440 : ℚ)) [(9 : ℚ), (-36 : ℚ), (84 : ℚ), (-126 : ℚ), (126 : ℚ), (-84 : ℚ), (36 : ℚ), (-9 : ℚ), (1 : ℚ)] 9 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A107968.P17219929968741639509.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 9) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A107968.P17219929968741639509.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7, o8] <;> norm_num
