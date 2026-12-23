import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3+(n-1)%2]` -/
theorem A047385.P4673758573056030179.correct : A047385.P4673758573056030179.Spec := by
  intro n
  induction n with
  | zero =>
    norm_num [A047385.P4673758573056030179.a, A047385.P4673758573056030179.f1, A047385, A047385.P5979542889575210673.a]
  | succ n ih =>
    have ha : A047385.P4673758573056030179.a (n + 1) = A047385.P4673758573056030179.a n + A047385.P4673758573056030179.f1 (n + 1) := by
      simp [A047385.P4673758573056030179.a, Finset.sum_range_succ]
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    · have ht : Int.tmod (2 * (k : ℤ)) 2 = 0 := by
        show (2 * (k : ℤ)) % 2 = 0
        omega
      have hf : A047385.P4673758573056030179.f1 (2 * k + 1) = 3 := by
        have heq : (((2 * k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) := by push_cast; ring
        simp only [A047385.P4673758573056030179.f1, SequenceMachineLib.memo_apply]
        simp [heq, ht]
      have hfloor1 : ⌊(((2 * k : ℕ) : ℚ) + 1) / 2⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hfloor2 : ⌊(((2 * k + 1 : ℕ) : ℚ) + 1) / 2⌋ = (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hA1 : A047385 (2 * k + 1) = 7 * (k : ℤ) + 2 := by
        simp only [A047385, A047385.P5979542889575210673.a, SequenceMachineLib.memo_apply]
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub, hfloor1]
        push_cast
        ring
      have hA2 : A047385 (2 * k + 1 + 1) = 7 * (k : ℤ) + 5 := by
        simp only [A047385, A047385.P5979542889575210673.a, SequenceMachineLib.memo_apply]
        have hsub : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
        rw [hsub, hfloor2]
        push_cast
        ring
      rw [ha, ih, hf, hA1, hA2]
      ring
    · have ht : Int.tmod (2 * (k : ℤ) + 1) 2 = 1 := by
        show (2 * (k : ℤ) + 1) % 2 = 1
        omega
      have hf : A047385.P4673758573056030179.f1 (2 * k + 1 + 1) = 4 := by
        have heq : (((2 * k + 1 + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by push_cast; ring
        simp only [A047385.P4673758573056030179.f1, SequenceMachineLib.memo_apply]
        simp [heq, ht]
      have hfloor1 : ⌊(((2 * k + 1 : ℕ) : ℚ) + 1) / 2⌋ = (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hfloor2 : ⌊(((2 * k + 1 + 1 : ℕ) : ℚ) + 1) / 2⌋ = (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hA1 : A047385 (2 * k + 1 + 1) = 7 * (k : ℤ) + 5 := by
        simp only [A047385, A047385.P5979542889575210673.a, SequenceMachineLib.memo_apply]
        have hsub : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
        rw [hsub, hfloor1]
        push_cast
        ring
      have hA2 : A047385 (2 * k + 1 + 1 + 1) = 7 * (k : ℤ) + 9 := by
        simp only [A047385, A047385.P5979542889575210673.a, SequenceMachineLib.memo_apply]
        have hsub : 2 * k + 1 + 1 + 1 - 1 = 2 * k + 1 + 1 := by omega
        rw [hsub, hfloor2]
        push_cast
        ring
      rw [ha, ih, hf, hA1, hA2]
      ring
