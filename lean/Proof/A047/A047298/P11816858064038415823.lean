import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(1, 2*n)-round(n/4)` -/
theorem A047298.P11816858064038415823.correct : A047298.P11816858064038415823.Spec := by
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
  have hx : Nat.xor 1 (2 * n) = 2 * n + 1 := hx_even n
  simp only [A047298.P11816858064038415823.a, A047298, A047298.P550719812268701662.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hx]
  unfold SequenceMachineLib.roundAway
  split_ifs with hnn
  · have hm1 := Int.le_ceil ((7 * (n : ℚ) + 2) / 2)
    have hm2 := Int.ceil_lt_add_one ((7 * (n : ℚ) + 2) / 2)
    have hc1 := Int.le_ceil (((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) / 2))
    have hc2 := Int.ceil_lt_add_one (((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) / 2))
    have hl1 := Int.floor_le ((n : ℚ) / 4 + 1 / 2)
    have hl2 := Int.lt_floor_add_one ((n : ℚ) / 4 + 1 / 2)
    have hi1 : 7 * (n : ℤ) + 2 ≤ 2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ := by
      have hr : 7 * (n : ℚ) + 2 ≤ 2 * (⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) := by linarith
      exact_mod_cast hr
    have hi2 : 2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ < 7 * (n : ℤ) + 4 := by
      have hr : 2 * (⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) < 7 * (n : ℚ) + 4 := by linarith
      exact_mod_cast hr
    have hi3 : ⌈(7 * (n : ℚ) + 2) / 2⌉ ≤ 2 * ⌈((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) / 2)⌉ := by
      have hr : (⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) ≤ 2 * (⌈((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) / 2)⌉ : ℚ) := by linarith
      exact_mod_cast hr
    have hi4 : 2 * ⌈((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) / 2)⌉ < ⌈(7 * (n : ℚ) + 2) / 2⌉ + 2 := by
      have hr : 2 * (⌈((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) / 2)⌉ : ℚ) < (⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) + 2 := by linarith
      exact_mod_cast hr
    have hi5 : 4 * ⌊(n : ℚ) / 4 + 1 / 2⌋ ≤ (n : ℤ) + 2 := by
      have hr : 4 * (⌊(n : ℚ) / 4 + 1 / 2⌋ : ℚ) ≤ (n : ℚ) + 2 := by linarith
      exact_mod_cast hr
    have hi6 : (n : ℤ) + 2 < 4 * ⌊(n : ℚ) / 4 + 1 / 2⌋ + 4 := by
      have hr : (n : ℚ) + 2 < 4 * (⌊(n : ℚ) / 4 + 1 / 2⌋ : ℚ) + 4 := by linarith
      exact_mod_cast hr
    omega
  · exfalso
    apply hnn
    positivity
