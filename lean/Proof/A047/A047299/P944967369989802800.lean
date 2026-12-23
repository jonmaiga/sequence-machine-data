import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-5)+7` with `a(0)=0, a(1)=1, a(2)=3, a(3)=4, a(4)=6` -/
theorem A047299.P944967369989802800.correct : A047299.P944967369989802800.Spec := by
  intro n
  have hrec : ∀ k, 5 ≤ k → P944967369989802800.a k =
      P944967369989802800.a (k - 5) + 7 := by
    intro k hk
    unfold P944967369989802800.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hk)]
    simp [show k - 5 < k by omega]
  have hB : ∀ k, A047299 (k + 1) =
      ⌊(((7 * (k + 1) : ℤ) - 5 : ℚ) / 5)⌋ := by
    intro k
    unfold A047299 P833141866872838248.a
    simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 5
    · interval_cases n <;>
        rw [hB] <;>
        simp [P944967369989802800.a, SequenceMachineLib.rec_of_lt] <;>
        rw [eq_comm] <;>
        norm_num [Int.floor_eq_iff]
    · have hn5 : 5 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have hIH := IH m (by omega)
      rw [hrec (m + 5) (by omega)]
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [hIH, hB m, hB (m + 5)]
      rw [← Int.floor_add_intCast]
      congr 1
      push_cast
      ring
