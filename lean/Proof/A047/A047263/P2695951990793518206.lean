import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-5)+6` with `a(0)=0, a(1)=1, a(2)=2, a(3)=4, a(4)=5` -/
theorem A047263.P2695951990793518206.correct : A047263.P2695951990793518206.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 5
    · interval_cases n <;> simp [P2695951990793518206.a, A047263, A047263.P10177617567604490545.a, SequenceMachineLib.rec_of_lt] <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      have ih := IH k (by omega)
      have hklt : k < k + 5 := by omega
      have hrec : (P2695951990793518206.a (k + 5) : ℤ) = (P2695951990793518206.a k : ℤ) + 6 := by
        have h : P2695951990793518206.a (k + 5) = P2695951990793518206.a k + 6 := by
          simp only [P2695951990793518206.a]
          rw [SequenceMachineLib.rec_of_le _ _ (Nat.le_add_left 5 k)]
          simp only [Nat.add_sub_cancel]
          rw [if_pos hklt]
        rw [h]
        push_cast
        ring
      rw [hrec, ih]
      have hf : ∀ m : ℕ, A047263 (m + 1) = (m + 1 : ℤ) + ⌊(((m : ℤ) - 3 : ℚ) / 5)⌋ := by
        intro m
        simp [A047263, A047263.P10177617567604490545.a]
      have hfloor : ⌊((((k + 5 : ℕ) : ℤ) - 3 : ℚ) / 5)⌋ = ⌊(((k : ℤ) - 3 : ℚ) / 5)⌋ + 1 := by
        have heq : ((((k + 5 : ℕ) : ℤ) - 3 : ℚ) / 5) = (((k : ℤ) - 3 : ℚ) / 5) + 1 := by
          push_cast
          ring
        rw [heq, Int.floor_add_one]
      rw [hf k, hf (k + 5), hfloor]
      push_cast
      ring
