import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7+a(n-2)` with `a(0)=2, a(1)=5` -/
theorem A047385.P3785291587924386380.correct : A047385.P3785291587924386380.Spec := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 2
  · interval_cases n
    · have ha : P3785291587924386380.a 0 = 2 := by
        simp [P3785291587924386380.a, SequenceMachineLib.rec_of_lt]
      rw [ha]
      norm_num [A047385, P5979542889575210673.a]
    · have ha : P3785291587924386380.a 1 = 5 := by
        simp [P3785291587924386380.a, SequenceMachineLib.rec_of_lt]
      rw [ha]
      norm_num [A047385, P5979542889575210673.a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have ha : P3785291587924386380.a (m + 2) = 7 + P3785291587924386380.a m := by
      have h1 := SequenceMachineLib.rec_of_le [2, 5] (fun n a => 7 + a (n - 2))
        (n := m + 2) (by exact Nat.le_add_left 2 m)
      simpa [P3785291587924386380.a] using h1
    have ih' := ih m (by omega)
    have hR : A047385 (m + 2 + 1) = 7 + A047385 (m + 1) := by
      have hf : ⌊(((m + 2 : ℕ) : ℚ) + 1) / 2⌋ = ⌊((m : ℚ) + 1) / 2⌋ + 1 := by
        have he : (((m + 2 : ℕ) : ℚ) + 1) / 2 = ((m : ℚ) + 1) / 2 + 1 := by
          push_cast
          ring
        rw [he, Int.floor_add_one]
      simp only [A047385, P5979542889575210673.a, SequenceMachineLib.memo_apply,
        Nat.add_sub_cancel]
      rw [hf]
      push_cast
      ring
    rw [ha]
    push_cast
    rw [ih']
    exact hR.symm
