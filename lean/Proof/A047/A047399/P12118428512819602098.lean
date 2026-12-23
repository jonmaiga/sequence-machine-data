import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(xor(1, 8*n)/3)` -/
theorem A047399.P12118428512819602098.correct : A047399.P12118428512819602098.Spec := by
  intro n
  have hx_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    show (1 ^^^ (2 * k)) = 2 * k + 1
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, h1, h2] <;> first | rfl | omega | simp_all
    | succ j =>
      have d1 : (2 * k) / 2 = k := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      have s1 : (2 * k) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have s2 : (2 * k + 1) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have h10 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      rw [Nat.testBit_xor, h10]
      simp only [Bool.false_xor, Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one, s1, s2, d1, d2]
  have hx : Nat.xor 1 (8 * n) = 8 * n + 1 := by
    have h := hx_even (4 * n)
    have h2 : 2 * (4 * n) = 8 * n := by ring
    rw [h2] at h
    exact h
  simp only [A047399.P12118428512819602098.a, A047399, A047399.P14141221754204852956.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hx]
  unfold SequenceMachineLib.roundAway
  split_ifs with hnn
  · rw [Int.floor_eq_iff]
    have hm1 : (⌊(n : ℚ) / 3⌋ : ℚ) ≤ (n : ℚ) / 3 := Int.floor_le _
    have hm2 : (n : ℚ) / 3 < (⌊(n : ℚ) / 3⌋ : ℚ) + 1 := Int.lt_floor_add_one _
    have hm1z : 3 * ⌊(n : ℚ) / 3⌋ ≤ (n : ℤ) := by
      have h : (3 : ℚ) * (⌊(n : ℚ) / 3⌋ : ℚ) ≤ (n : ℚ) := by linarith
      exact_mod_cast h
    have hm2z : (n : ℤ) < 3 * ⌊(n : ℚ) / 3⌋ + 3 := by
      have h : (n : ℚ) < 3 * (⌊(n : ℚ) / 3⌋ : ℚ) + 3 := by linarith
      exact_mod_cast h
    have hdq0 : (0 : ℚ) ≤ (n : ℚ) - 3 * (⌊(n : ℚ) / 3⌋ : ℚ) := by
      have h : (0 : ℤ) ≤ (n : ℤ) - 3 * ⌊(n : ℚ) / 3⌋ := by omega
      exact_mod_cast h
    have hdq2 : (n : ℚ) - 3 * (⌊(n : ℚ) / 3⌋ : ℚ) ≤ 2 := by
      have h : (n : ℤ) - 3 * ⌊(n : ℚ) / 3⌋ ≤ 2 := by omega
      exact_mod_cast h
    push_cast
    constructor <;> linarith
  · exfalso
    apply hnn
    positivity
