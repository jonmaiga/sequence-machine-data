import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((xor(1, 7*n)+1)/4)` -/
theorem A047377.P14012726546075544724.correct : A047377.P14012726546075544724.Spec := by
  intro n
  have hn : n + 1 - 1 = n := by omega
  simp only [P14012726546075544724.a, A047377.P13747638712742402340.a, A047377, SequenceMachineLib.memo_apply, hn]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have hx : Nat.xor 1 (7 * (k + k)) = 7 * (k + k) + 1 := by
      change (1 ^^^ (7 * (k + k))) = 7 * (k + k) + 1
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        rw [Nat.testBit_xor]
        simp [Nat.testBit, show (7 * (k + k)) % 2 = 0 by omega, show (7 * (k + k) + 1) % 2 = 1 by omega] <;> omega
      | succ i =>
        rw [Nat.testBit_xor]
        have h1 : (7 * (k + k)) / 2 = 7 * k := by omega
        have h2 : (7 * (k + k) + 1) / 2 = 7 * k := by omega
        simp [Nat.testBit_succ, h1, h2]
    have hA : ⌊(((k + k : ℕ) : ℚ) / 2)⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hb1 := Int.floor_le ((((k + k : ℤ) : ℚ) - 2) / 4)
    have hb2 := Int.lt_floor_add_one ((((k + k : ℤ) : ℚ) - 2) / 4)
    rw [hx, hA, Int.floor_eq_iff]
    constructor <;> push_cast at hb1 hb2 ⊢ <;> linarith
  · subst hk
    have hx : Nat.xor 1 (7 * (2 * k + 1)) = 14 * k + 6 := by
      change (1 ^^^ (7 * (2 * k + 1))) = 14 * k + 6
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        rw [Nat.testBit_xor]
        simp [Nat.testBit, show (7 * (2 * k + 1)) % 2 = 1 by omega, show (14 * k + 6) % 2 = 0 by omega] <;> omega
      | succ i =>
        rw [Nat.testBit_xor]
        have h1 : (7 * (2 * k + 1)) / 2 = 7 * k + 3 := by omega
        have h2 : (14 * k + 6) / 2 = 7 * k + 3 := by omega
        simp [Nat.testBit_succ, h1, h2]
    have hA : ⌊(((2 * k + 1 : ℕ) : ℚ) / 2)⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hb1 := Int.floor_le ((((2 * k + 1 : ℤ) : ℚ) - 2) / 4)
    have hb2 := Int.lt_floor_add_one ((((2 * k + 1 : ℤ) : ℚ) - 2) / 4)
    rw [hx, hA, Int.floor_eq_iff]
    constructor <;> push_cast at hb1 hb2 ⊢ <;> linarith
