import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(xor(3, 12*n)/5)-n` -/
theorem A047301.P7091372331407673759.correct : A047301.P7091372331407673759.Spec := by
  intro n
  have key : Nat.xor 3 (12 * n) = 12 * n + 3 := by
    apply Nat.eq_of_testBit_eq
    intro i
    show ((3 : ℕ) ^^^ (12 * n)).testBit i = (12 * n + 3).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        have h1 : 12 * n % 2 = 0 := by omega
        have h2 : (12 * n + 3) % 2 = 1 := by omega
        simp [h1, h2]
    | succ k =>
        cases k with
        | zero =>
            have h1 : (12 * n) / 2 = 6 * n := by omega
            have h2 : (12 * n + 3) / 2 = 6 * n + 1 := by omega
            have h3 : 6 * n % 2 = 0 := by omega
            have h4 : (6 * n + 1) % 2 = 1 := by omega
            simp [Nat.testBit_succ, h1, h2, h3, h4]
        | succ k =>
            have h1 : (12 * n) / 2 / 2 = 3 * n := by omega
            have h2 : (12 * n + 3) / 2 / 2 = 3 * n := by omega
            simp [Nat.testBit_succ, h1, h2]
  have hpos : (0 : ℚ) ≤ (1 + 7 * (n : ℚ)) / 5 := by
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
    linarith
  simp only [P7091372331407673759.a, A047301, A047301.P17165125313469114457.a, SequenceMachineLib.memo_apply, SequenceMachineLib.roundAway, Nat.add_sub_cancel]
  rw [if_pos hpos, key]
  have hb1 := Int.floor_le (((12 * n + 3 : ℕ) : ℚ) / 5)
  have hb2 := Int.lt_floor_add_one (((12 * n + 3 : ℕ) : ℚ) / 5)
  push_cast at hb1 hb2
  have hz1 : 5 * ⌊(((12 * n + 3 : ℕ) : ℚ) / 5)⌋ ≤ 12 * (n : ℤ) + 3 := by
    have hq : ((5 * ⌊(((12 * n + 3 : ℕ) : ℚ) / 5)⌋ : ℤ) : ℚ) ≤ 12 * (n : ℚ) + 3 := by
      push_cast
      linarith
    exact_mod_cast hq
  have hz2 : 12 * (n : ℤ) + 3 < 5 * ⌊(((12 * n + 3 : ℕ) : ℚ) / 5)⌋ + 5 := by
    have hq : ((12 * (n : ℤ) + 3 : ℤ) : ℚ) < ((5 * ⌊(((12 * n + 3 : ℕ) : ℚ) / 5)⌋ + 5 : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq
  have hstrong : 12 * (n : ℤ) + 3 ≤ 5 * ⌊(((12 * n + 3 : ℕ) : ℚ) / 5)⌋ + 4 := by omega
  have hz1q : ((5 * ⌊(((12 * n + 3 : ℕ) : ℚ) / 5)⌋ : ℤ) : ℚ) ≤ ((12 * (n : ℤ) + 3 : ℤ) : ℚ) := by exact_mod_cast hz1
  have hstrongq : ((12 * (n : ℤ) + 3 : ℤ) : ℚ) ≤ ((5 * ⌊(((12 * n + 3 : ℕ) : ℚ) / 5)⌋ + 4 : ℤ) : ℚ) := by exact_mod_cast hstrong
  push_cast at hz1q hstrongq
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith
