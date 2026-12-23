import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(2-A047362(n+1))` -/
theorem A047361.P2025400771219070665.correct : A047361.P2025400771219070665.Spec := by
  intro n
  have hf : (0 : ℤ) ≤ ⌊(n : ℚ) / 4⌋ := Int.floor_nonneg.mpr (by positivity)
  have hn : (0 : ℤ) ≤ (n : ℤ) := by positivity
  have hpos : 0 ≤ A047361 (n + 1) := by
    simp only [A047361, A047361.P13751878751282116356.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    push_cast
    linarith
  have hneg : 2 - A047362 (n + 1) = -A047361 (n + 1) := by
    simp only [A047362, A047361, A047362.P986576239208204357.a, A047361.P13751878751282116356.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    push_cast
    ring
  simp only [P2025400771219070665.a, SequenceMachineLib.memo_apply]
  rw [hneg, abs_neg, abs_of_nonneg hpos]
