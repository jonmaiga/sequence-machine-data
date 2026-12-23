import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(1-A047362(n+1))` -/
theorem A047338.P17799434262877797721.correct : A047338.P17799434262877797721.Spec := by
  intro n
  have hf : (0 : ℤ) ≤ ⌊(n : ℚ) / 4⌋ := Int.floor_nonneg.mpr (by positivity)
  have hn : (0 : ℤ) ≤ (n : ℤ) := by positivity
  have hpos : 0 ≤ A047338 (n + 1) := by
    simp only [A047338, A047338.P6849355561173755493.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    push_cast
    linarith
  have hneg : 1 - A047362 (n + 1) = -A047338 (n + 1) := by
    simp only [A047362, A047338, A047362.P986576239208204357.a, A047338.P6849355561173755493.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    push_cast
    ring
  simp only [P17799434262877797721.a, SequenceMachineLib.memo_apply]
  rw [hneg, abs_neg, abs_of_nonneg hpos]
