import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, 3*n)+n+2` -/
theorem A047398.P13812660130570671667.correct : A047398.P13812660130570671667.Spec := by
  intro n
  have hlor : ∀ m : ℕ, Nat.lor 1 (3 * m) = 3 * m + (m + 1) % 2 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (3 * m)).testBit i = (3 * m + (m + 1) % 2).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hodd : (3 * m + (m + 1) % 2) % 2 = 1 := by omega
        simp [Nat.testBit_zero, hodd]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (3 * m + (m + 1) % 2) / 2 = (3 * m) / 2 := by omega
        simp only [Nat.testBit_succ, h0, h1]
        simp
  have hmain := hlor n
  simp only [P13812660130570671667.a, A047398, P3880250006736175098.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hmain]
  push_cast
  ring
