import Prog.A064.A0642
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A064203: a(n) = n*(n^2 - 1)*(n+2)*(2*n^5 + 14*n^4 + 49*n^3 + 91*n^2 + 90*n + 18)/324. -/
theorem A064203.anchor (n : ℕ) :
    (A064203 n : ℚ) = (n : ℚ) * ((n : ℚ) ^ 2 - 1) * ((n : ℚ) + 2) * (2 * (n : ℚ) ^ 5 + 14 * (n : ℚ) ^ 4 + 49 * (n : ℚ) ^ 3 + 91 * (n : ℚ) ^ 2 + 90 * (n : ℚ) + 18) / 324 := by
  have o0 : SequenceMachineLib.ogf [0, 0, 92, 580, 920, 540, 100, 8] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [0, 0, 92, 580, 920, 540, 100, 8] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 1 = 0 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [0, 0, 92, 580, 920, 540, 100, 8] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 2 = 92 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [0, 0, 92, 580, 920, 540, 100, 8] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 3 = 1500 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [0, 0, 92, 580, 920, 540, 100, 8] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 4 = 11780 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  have o5 : SequenceMachineLib.ogf [0, 0, 92, 580, 920, 540, 100, 8] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 5 = 61880 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4]
  have o6 : SequenceMachineLib.ogf [0, 0, 92, 580, 920, 540, 100, 8] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 6 = 249480 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5]
  have o7 : SequenceMachineLib.ogf [0, 0, 92, 580, 920, 540, 100, 8] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 7 = 831992 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6]
  have o8 : SequenceMachineLib.ogf [0, 0, 92, 580, 920, 540, 100, 8] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 8 = 2403800 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7]
  have o9 : SequenceMachineLib.ogf [0, 0, 92, 580, 920, 540, 100, 8] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 9 = 6205760 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3, o4, o5, o6, o7, o8]
  simp only [A064203]
  push_cast
  refine SequenceProof.eq_of_lags (fun n => (A064203.P15791012687366591583.a n : ℚ)) (fun n => ((n : ℚ) * ((n : ℚ) ^ 2 - 1) * ((n : ℚ) + 2) * (2 * (n : ℚ) ^ 5 + 14 * (n : ℚ) ^ 4 + 49 * (n : ℚ) ^ 3 + 91 * (n : ℚ) ^ 2 + 90 * (n : ℚ) + 18) / 324 : ℚ)) [(10 : ℚ), (-45 : ℚ), (120 : ℚ), (-210 : ℚ), (252 : ℚ), (-210 : ℚ), (120 : ℚ), (-45 : ℚ), (10 : ℚ), (-1 : ℚ)] 10 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A064203.P15791012687366591583.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 10) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A064203.P15791012687366591583.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9] <;> norm_num
