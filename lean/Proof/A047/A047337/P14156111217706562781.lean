import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A130497(n)-1+n` -/
theorem A047337.P14156111217706562781.correct : A047337.P14156111217706562781.Spec := by
  intro n
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by omega), by omega⟩
  interval_cases r
  · simp only [A047337.P14156111217706562781.a, A047337, A130497, A047337.P7049335754857642427.a, A130497.P10916058717388302017.a, SequenceMachineLib.memo_apply, add_tsub_cancel_right, add_zero]
    have hdiv : ⌊(↑(5 * q) : ℚ) / 5⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have h6 : ⌊6 * (↑(5 * q) : ℚ) / 5⌋ = 6 * (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have houter : ⌊(7 : ℚ) / 6 * (↑(6 * (q : ℤ)) : ℚ)⌋ = 7 * (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hdiv, h6, houter]
    push_cast
    ring
  · simp only [A047337.P14156111217706562781.a, A047337, A130497, A047337.P7049335754857642427.a, A130497.P10916058717388302017.a, SequenceMachineLib.memo_apply, add_tsub_cancel_right, add_zero]
    have hdiv : ⌊(↑(5 * q + 1) : ℚ) / 5⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have h6 : ⌊6 * (↑(5 * q + 1) : ℚ) / 5⌋ = 6 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have houter : ⌊(7 : ℚ) / 6 * (↑(6 * (q : ℤ) + 1) : ℚ)⌋ = 7 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hdiv, h6, houter]
    push_cast
    ring
  · simp only [A047337.P14156111217706562781.a, A047337, A130497, A047337.P7049335754857642427.a, A130497.P10916058717388302017.a, SequenceMachineLib.memo_apply, add_tsub_cancel_right, add_zero]
    have hdiv : ⌊(↑(5 * q + 2) : ℚ) / 5⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have h6 : ⌊6 * (↑(5 * q + 2) : ℚ) / 5⌋ = 6 * (q : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have houter : ⌊(7 : ℚ) / 6 * (↑(6 * (q : ℤ) + 2) : ℚ)⌋ = 7 * (q : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hdiv, h6, houter]
    push_cast
    ring
  · simp only [A047337.P14156111217706562781.a, A047337, A130497, A047337.P7049335754857642427.a, A130497.P10916058717388302017.a, SequenceMachineLib.memo_apply, add_tsub_cancel_right, add_zero]
    have hdiv : ⌊(↑(5 * q + 3) : ℚ) / 5⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have h6 : ⌊6 * (↑(5 * q + 3) : ℚ) / 5⌋ = 6 * (q : ℤ) + 3 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have houter : ⌊(7 : ℚ) / 6 * (↑(6 * (q : ℤ) + 3) : ℚ)⌋ = 7 * (q : ℤ) + 3 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hdiv, h6, houter]
    push_cast
    ring
  · simp only [A047337.P14156111217706562781.a, A047337, A130497, A047337.P7049335754857642427.a, A130497.P10916058717388302017.a, SequenceMachineLib.memo_apply, add_tsub_cancel_right, add_zero]
    have hdiv : ⌊(↑(5 * q + 4) : ℚ) / 5⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have h6 : ⌊6 * (↑(5 * q + 4) : ℚ) / 5⌋ = 6 * (q : ℤ) + 4 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have houter : ⌊(7 : ℚ) / 6 * (↑(6 * (q : ℤ) + 4) : ℚ)⌋ = 7 * (q : ℤ) + 4 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hdiv, h6, houter]
    push_cast
    ring
