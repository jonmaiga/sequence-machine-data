import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A113804(n+1)/2` -/
theorem A047385.P6689206954506117054.correct : A047385.P6689206954506117054.Spec := by
  have h0 : A113804.P15060136249329139483.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(4 : ℤ)])
      (step := fun n a => (14 * n : ℤ) - a (n - 1)) (n := 0) (by norm_num)
    simpa [A113804.P15060136249329139483.a] using h
  have hstep : ∀ n : ℕ, A113804.P15060136249329139483.a (n + 1) =
      14 * ((n + 1 : ℕ) : ℤ) - A113804.P15060136249329139483.a n := by
    intro n
    have hlt : n < n + 1 := by omega
    have h := SequenceMachineLib.rec_of_le (seeds := [(4 : ℤ)])
      (step := fun n a => (14 * n : ℤ) - a (n - 1)) (n := n + 1) (by simp)
    simpa [A113804.P15060136249329139483.a, hlt] using h
  have hfloor : ∀ n : ℕ,
      ⌊((n : ℚ) + 1) / 2⌋ + ⌊(((n : ℚ) + 1) + 1) / 2⌋ = (n : ℤ) + 1 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have e1 : ((n : ℚ) + 1) / 2 = (k : ℚ) + 1 / 2 := by
        rw [hk]
        push_cast
        ring
      have e2 : (((n : ℚ) + 1) + 1) / 2 = (k : ℚ) + 1 := by
        rw [hk]
        push_cast
        ring
      have f1 : ⌊(k : ℚ) + 1 / 2⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have f2 : ⌊(k : ℚ) + 1⌋ = (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [e1, e2, f1, f2, hk]
      push_cast
      ring
    · have e1 : ((n : ℚ) + 1) / 2 = (k : ℚ) + 1 := by
        rw [hk]
        push_cast
        ring
      have e2 : (((n : ℚ) + 1) + 1) / 2 = (k : ℚ) + 3 / 2 := by
        rw [hk]
        push_cast
        ring
      have f1 : ⌊(k : ℚ) + 1⌋ = (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have f2 : ⌊(k : ℚ) + 3 / 2⌋ = (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [e1, e2, f1, f2, hk]
      push_cast
      ring
  have hB : ∀ n : ℕ, A113804.P15060136249329139483.a n =
      8 * (n : ℤ) + 4 - 2 * ⌊((n : ℚ) + 1) / 2⌋ := by
    intro n
    induction n with
    | zero =>
        have hf0 : ⌊((0 : ℚ) + 1) / 2⌋ = (0 : ℤ) := by
          rw [Int.floor_eq_iff]
          norm_num
        rw [h0]
        simp only [Nat.cast_zero]
        rw [hf0]
        norm_num
    | succ k ih =>
        have hf := hfloor k
        rw [hstep k, ih]
        simp only [Nat.cast_add, Nat.cast_one]
        linarith [hf]
  intro n
  have e1 : P6689206954506117054.a n = (A113804 (n + 1) : ℚ) / 2 := by
    simp only [P6689206954506117054.a, SequenceMachineLib.memo_apply]
  have e2 : A113804 (n + 1) = A113804.P15060136249329139483.a n := by
    simp only [A113804, Nat.add_sub_cancel]
  have e3 : A047385 (n + 1) =
      4 * ((n : ℤ) + 1) - 2 - ⌊((n : ℚ) + 1) / 2⌋ := by
    simp only [A047385, A047385.P5979542889575210673.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [e1, e2, e3, hB n]
  push_cast
  ring
