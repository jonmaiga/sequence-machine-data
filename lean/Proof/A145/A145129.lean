import Prog.A145.A1451
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A145129: a(n) = 1 + (9960 + (6804 + (2464 + (735 + (175 + (21 + n)*n)*n)*n)*n)*n)*n/5040. -/
theorem A145129.anchor (n : ℕ) :
    (A145129 n : ℚ) = 1 + (9960 + (6804 + (2464 + (735 + (175 + (21 + (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ) / 5040 := by
  have o0 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 1 = 5 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 2 = 18 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 3 = 56 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 4 = 155 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 5 = 386 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 6 = 876 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [1, -3, 6, -4, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] 7 = 1836 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  simp only [A145129]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A145129.P11278263652580637980.a n : ℚ)) (fun n => (1 + (9960 + (6804 + (2464 + (735 + (175 + (21 + (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ)) * (n : ℚ) / 5040 : ℚ)) [(8 : ℚ), (-28 : ℚ), (56 : ℚ), (-70 : ℚ), (56 : ℚ), (-28 : ℚ), (8 : ℚ), (-1 : ℚ)] 8 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A145129.P11278263652580637980.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 8) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A145129.P11278263652580637980.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7] <;> norm_num
