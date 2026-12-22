import Prog.A305.A3058
import Proof.Lib.OgfRec
import Proof.Lib.LinRec

/-- A305863: a(n) = 6144*5^n - 12288*4^n + 7616*3^n - 1472*2^n + 41. -/
theorem A305863.anchor (n : ℕ) :
    A305863 n = 6144 * 5 ^ n - 12288 * 4 ^ n + 7616 * 3 ^ n - 1472 * 2 ^ n + 41 := by
  have o0 : SequenceMachineLib.ogf [41, 898, 479, -490, 56] [1, -15, 85, -225, 274, -120] 0 = 41 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ]
  have o1 : SequenceMachineLib.ogf [41, 898, 479, -490, 56] [1, -15, 85, -225, 274, -120] 1 = 1513 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0]
  have o2 : SequenceMachineLib.ogf [41, 898, 479, -490, 56] [1, -15, 85, -225, 274, -120] 2 = 19689 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : SequenceMachineLib.ogf [41, 898, 479, -490, 56] [1, -15, 85, -225, 274, -120] 3 = 175465 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : SequenceMachineLib.ogf [41, 898, 479, -490, 56] [1, -15, 85, -225, 274, -120] 4 = 1287657 := by
    rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  simp only [A305863]
  refine SequenceProof.eq_of_lags (fun n => A305863.P16242861854038613450.a n) (fun n => (6144 * 5 ^ n - 12288 * 4 ^ n + 7616 * 3 ^ n - 1472 * 2 ^ n + 41 : ℤ)) [(15 : ℤ), (-85 : ℤ), (225 : ℤ), (-274 : ℤ), (120 : ℤ)] 5 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
  · simp only [A305863.P16242861854038613450.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ (m + 5) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
    push_cast
    ring
  · interval_cases n <;> simp only [A305863.P16242861854038613450.a, SequenceMachineLib.memo_apply, o0, o1, o2, o3, o4] <;> norm_num
