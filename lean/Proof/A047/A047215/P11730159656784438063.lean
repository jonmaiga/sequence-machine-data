import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3-and(1, n)]-3` -/
theorem A047215.P11730159656784438063.correct : A047215.P11730159656784438063.Spec := by
  unfold P11730159656784438063.Spec
  intro n
  have hf : ∀ j, P11730159656784438063.f1 j = 3 - ((j % 2 : ℕ) : ℤ) := by
    intro j
    simp [P11730159656784438063.f1] <;> omega
  have ha : ∀ m, P11730159656784438063.a m = 3 * (m : ℤ) - (((m + 1) / 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero => simp [P11730159656784438063.a, hf]
    | succ m ih =>
      have hstep : P11730159656784438063.a (m + 1) = P11730159656784438063.a m + P11730159656784438063.f1 (m + 1) := by
        simp only [P11730159656784438063.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ] <;> ring
      rw [hstep, ih, hf (m + 1)]
      push_cast
      omega
  have hR : A047215 n = 3 * (n : ℤ) - (((n + 1) / 2 : ℕ) : ℤ) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have hd : (k + k + 1) / 2 = k := by omega
      rw [hd]
      simp only [A047215, P13086733239284223739.a, SequenceMachineLib.memo_apply]
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · subst hk
      have hd : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hd]
      simp only [A047215, P13086733239284223739.a, SequenceMachineLib.memo_apply]
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
  rw [ha n, hR]
