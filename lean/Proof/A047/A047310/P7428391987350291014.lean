import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((or(1, 7*n)+3)/6)` -/
theorem A047310.P7428391987350291014.correct : A047310.P7428391987350291014.Spec := by
  intro n
  have hlor_even : ∀ m : ℕ, m % 2 = 0 → Nat.lor 1 m = m + 1 := by
    intro m hm
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 m = 1 ||| m from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      have hm1 : (m + 1) % 2 = 1 := by omega
      simp [Nat.testBit_zero, hm, hm1]
    | succ k =>
      have hd : (m + 1) / 2 = m / 2 := by omega
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hd, hd1]
      simp
  have hlor_odd : ∀ m : ℕ, m % 2 = 1 → Nat.lor 1 m = m := by
    intro m hm
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 m = 1 ||| m from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      simp [Nat.testBit_zero, hm]
    | succ k =>
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hd1]
      simp
  have hleft : P7428391987350291014.a n = ⌊(Nat.lor 1 (7 * n) + 3 : ℚ) / 6⌋ := by
    simp [P7428391987350291014.a]
  have hright : A047310 (n + 1) = (n + 1 : ℤ) + ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋ := by
    simp [A047310, P10678796183830068591.a]
  have ht_int1 : 6 * ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋ ≤ (n : ℤ) - 2 := by
    have ht1 : (⌊(((n : ℤ) - 2 : ℚ) / 6)⌋ : ℚ) ≤ (((n : ℤ) - 2 : ℚ) / 6) := Int.floor_le _
    have h : (6 : ℚ) * (⌊(((n : ℤ) - 2 : ℚ) / 6)⌋ : ℚ) ≤ (((n : ℤ) - 2 : ℚ)) := by linarith
    exact_mod_cast h
  have ht_int2 : (n : ℤ) - 2 < 6 * ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋ + 6 := by
    have ht2 : (((n : ℤ) - 2 : ℚ) / 6) < (⌊(((n : ℤ) - 2 : ℚ) / 6)⌋ : ℚ) + 1 := Int.lt_floor_add_one _
    have h : (((n : ℤ) - 2 : ℚ)) < (6 : ℚ) * (⌊(((n : ℤ) - 2 : ℚ) / 6)⌋ : ℚ) + 6 := by linarith
    exact_mod_cast h
  by_cases heven : n % 2 = 0
  · have hm : (7 * n) % 2 = 0 := by omega
    have hlor : Nat.lor 1 (7 * n) = 7 * n + 1 := hlor_even _ hm
    rw [hleft, hright, Int.floor_eq_iff, hlor]
    constructor
    · have hInt : 6 * (((n : ℤ) + 1) + ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋) ≤ 7 * (n : ℤ) + 4 := by omega
      have hQ : ((6 * (((n : ℤ) + 1) + ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋) : ℤ) : ℚ) ≤ ((7 * (n : ℤ) + 4 : ℤ) : ℚ) := by exact_mod_cast hInt
      push_cast at hQ
      push_cast
      linarith
    · have hInt : 7 * (n : ℤ) + 4 < 6 * (((n : ℤ) + 1) + ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋) + 6 := by omega
      have hQ : ((7 * (n : ℤ) + 4 : ℤ) : ℚ) < ((6 * (((n : ℤ) + 1) + ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋) + 6 : ℤ) : ℚ) := by exact_mod_cast hInt
      push_cast at hQ
      push_cast
      linarith
  · have hodd : n % 2 = 1 := by omega
    have hm : (7 * n) % 2 = 1 := by omega
    have hlor : Nat.lor 1 (7 * n) = 7 * n := hlor_odd _ hm
    rw [hleft, hright, Int.floor_eq_iff, hlor]
    constructor
    · have hInt : 6 * (((n : ℤ) + 1) + ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋) ≤ 7 * (n : ℤ) + 3 := by omega
      have hQ : ((6 * (((n : ℤ) + 1) + ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋) : ℤ) : ℚ) ≤ ((7 * (n : ℤ) + 3 : ℤ) : ℚ) := by exact_mod_cast hInt
      push_cast at hQ
      push_cast
      linarith
    · have hInt : 7 * (n : ℤ) + 3 < 6 * (((n : ℤ) + 1) + ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋) + 6 := by omega
      have hQ : ((7 * (n : ℤ) + 3 : ℤ) : ℚ) < ((6 * (((n : ℤ) + 1) + ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋) + 6 : ℤ) : ℚ) := by exact_mod_cast hInt
      push_cast at hQ
      push_cast
      linarith
