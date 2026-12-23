import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n+floor((3*(n+1)-2-(n+1)%2)/2)` -/
theorem A047345.P4630408801815361540.correct : A047345.P4630408801815361540.Spec := by
  intro n
  simp only [P4630408801815361540.a, A047345, A047345.P6949138983340683766.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    rw [hmod]
    push_cast
    have hf : (3 * (2 * (k : ℚ) + 1) - 2 - 1) / 2 = ((3 * (k : ℤ) : ℤ) : ℚ) := by
      push_cast
      ring
    have hc : (7 * (2 * (k : ℚ))) / 2 = ((7 * (k : ℤ) : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hf, hc]
    simp only [Int.floor_intCast, Int.ceil_intCast]
    ring
  · have hn : n = 2 * k + 1 := by omega
    subst hn
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    rw [hmod]
    push_cast
    simp only [sub_zero]
    have hf : (3 * (2 * (k : ℚ) + 1 + 1) - 2) / 2 = ((3 * (k : ℤ) + 2 : ℤ) : ℚ) := by
      push_cast
      ring
    have hc : ⌈(7 * (2 * (k : ℚ) + 1)) / 2⌉ = 7 * (k : ℤ) + 4 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hf, hc]
    simp only [Int.floor_intCast]
    ring
