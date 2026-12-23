import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(5*n-n%2)/2` -/
theorem A047215.P16446712125545509397.correct : A047215.P16446712125545509397.Spec := by
  intro n
  have hex : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  obtain ⟨k, rfl | rfl⟩ := hex
  · have hmod : (2 * k) % 2 = 0 := by omega
    simp only [P16446712125545509397.a, A047215, P13086733239284223739.a,
      SequenceMachineLib.memo_apply, hmod]
    push_cast
    have hf : ⌊5 * (2 * (k : ℚ)) / 2⌋ = 5 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hf]
    push_cast
    ring
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp only [P16446712125545509397.a, A047215, P13086733239284223739.a,
      SequenceMachineLib.memo_apply, hmod]
    push_cast
    have hf : ⌊5 * (2 * (k : ℚ) + 1) / 2⌋ = 5 * (k : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hf]
    push_cast
    ring
