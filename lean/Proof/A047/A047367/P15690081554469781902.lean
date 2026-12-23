import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A288156(n)+n` -/
theorem A047367.P15690081554469781902.correct : A047367.P15690081554469781902.Spec := by
  intro n
  have e1 : P15690081554469781902.a n = ⌊(2 * (n : ℚ) + 1) / 5⌋ + (n : ℤ) := rfl
  have e2 : A047367 (n + 1) = ⌊(7 * (n : ℚ) + 1) / 5⌋ := rfl
  have h : (7 * (n : ℚ) + 1) / 5 = (2 * (n : ℚ) + 1) / 5 + ((n : ℤ) : ℚ) := by push_cast; ring
  rw [e1, e2, h, Int.floor_add_intCast]
