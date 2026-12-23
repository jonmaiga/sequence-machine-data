import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(xor(1, 6*n)/5)` -/
theorem A047256.P10138192693520938030.correct : A047256.P10138192693520938030.Spec := by
  intro n
  have key2 : ∀ m : ℕ, Nat.xor 1 (2 * m) = 2 * m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 : ℕ) ^^^ (2 * m)).testBit i = (2 * m + 1).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero => simp
    | succ k =>
        have h1 : (2 * m) / 2 = m := by omega
        have h2 : (2 * m + 1) / 2 = m := by omega
        simp [Nat.testBit_succ, h1, h2]
  have key : Nat.xor 1 (6 * n) = 6 * n + 1 := by
    have h := key2 (3 * n)
    rw [show 2 * (3 * n) = 6 * n from by ring] at h
    exact h
  simp only [P10138192693520938030.a, A047256, A047256.P10615447941484584023.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [key, Int.floor_eq_iff]
  have h1 := Int.floor_le (((n + 1 : ℕ) : ℚ) / 5)
  have h2 := Int.lt_floor_add_one (((n + 1 : ℕ) : ℚ) / 5)
  push_cast at h1 h2 ⊢
  constructor <;> linarith
