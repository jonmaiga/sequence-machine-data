import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(7*n-a(n-1))` with `a(0)=2` -/
theorem A047385.P12048055467036060411.correct : A047385.P12048055467036060411.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 1
    · interval_cases n
      norm_num [P12048055467036060411.a, A047385, A047385.P5979542889575210673.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have ihprev := ih m (by omega)
      have hrec : P12048055467036060411.a (m + 1) = 7 * ((m + 1 : ℕ) : ℤ) - P12048055467036060411.a m := by
        simp only [P12048055467036060411.a]
        rw [SequenceMachineLib.rec_of_le ([2] : List ℤ) _ (by omega : 1 ≤ m + 1)]
        simp
      have hfloor : ∀ t : ℕ, ⌊((t : ℚ) + 1) / 2⌋ + ⌊(((t : ℚ) + 1) + 1) / 2⌋ = (t : ℤ) + 1 := by
        intro t
        rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hf1 : ⌊(((k + k : ℕ) : ℚ) + 1) / 2⌋ = (k : ℤ) := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          have hf2 : ⌊((((k + k : ℕ) : ℚ) + 1) + 1) / 2⌋ = (k : ℤ) + 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          rw [hf1, hf2]
          push_cast
          ring
        · have hf1 : ⌊(((2 * k + 1 : ℕ) : ℚ) + 1) / 2⌋ = (k : ℤ) + 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          have hf2 : ⌊((((2 * k + 1 : ℕ) : ℚ) + 1) + 1) / 2⌋ = (k : ℤ) + 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          rw [hf1, hf2]
          push_cast
          ring
      rw [hrec, ihprev]
      have hf := hfloor m
      simp only [A047385, A047385.P5979542889575210673.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      push_cast
      first | linarith [hf] | omega | linear_combination hf
