import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-floor(xor(1, n)/4)` -/
theorem A047293.P10610326971472849406.correct : A047293.P10610326971472849406.Spec := by
  intro n
  have hfloor4 : ∀ m : ℕ, ⌊(m : ℚ) / 4⌋ = ((m / 4 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have h1 : 4 * (m / 4) ≤ m := by omega
    have h2 : m < 4 * (m / 4) + 4 := by omega
    have h1q : (4 : ℚ) * ((m / 4 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
    have h2q : (m : ℚ) < (4 : ℚ) * ((m / 4 : ℕ) : ℚ) + 4 := by exact_mod_cast h2
    constructor <;> linarith
  have hfloor2 : ∀ m : ℕ, ⌊(m : ℚ) / 2⌋ = ((m / 2 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have h1 : 2 * (m / 2) ≤ m := by omega
    have h2 : m < 2 * (m / 2) + 2 := by omega
    have h1q : (2 : ℚ) * ((m / 2 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
    have h2q : (m : ℚ) < (2 : ℚ) * ((m / 2 : ℕ) : ℚ) + 2 := by exact_mod_cast h2
    constructor <;> linarith
  have hceil : ∀ m : ℕ, ⌈(m : ℚ) / 2⌉ = (((m + 1) / 2 : ℕ) : ℤ) := by
    intro m
    rw [Int.ceil_eq_iff]
    simp only [Int.cast_natCast]
    have h1 : m ≤ 2 * ((m + 1) / 2) := by omega
    have h2 : 2 * ((m + 1) / 2) ≤ m + 1 := by omega
    have h1q : (m : ℚ) ≤ (2 : ℚ) * (((m + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast h1
    have h2q : (2 : ℚ) * (((m + 1) / 2 : ℕ) : ℚ) ≤ (m : ℚ) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  have hRhs : ∀ n : ℕ, ⌊(⌈(7 * n + 2 : ℚ) / 2⌉ : ℚ) / 2⌋ = (((7 * n + 3) / 2 / 2 : ℕ) : ℤ) := by
    intro n
    have hcast : (7 * n + 2 : ℚ) = ((7 * n + 2 : ℕ) : ℚ) := by simp
    rw [hcast, hceil]
    simp only [Int.cast_natCast]
    rw [hfloor2]
  have hx_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (1 ^^^ (2 * k)) i = Nat.testBit (2 * k + 1) i
    rw [Nat.testBit_xor]
    by_cases hi : i = 0
    · subst hi
      have hm1 : (2 * k) % 2 = 0 := by omega
      have hm2 : (2 * k + 1) % 2 = 1 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hm1, hm2]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hs1 : (2 * k) >>> 1 = k := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have hs2 : (2 * k + 1) >>> 1 = k := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have h1 : Nat.testBit 1 (j + 1) = false := by
        rw [show j + 1 = 1 + j by omega, ← Nat.testBit_shiftRight]
        have h10 : (1 : ℕ) >>> 1 = 0 := rfl
        rw [h10]
        simp
      have e1 : Nat.testBit (2 * k) (j + 1) = Nat.testBit k j := by
        rw [show j + 1 = 1 + j by omega, ← Nat.testBit_shiftRight, hs1]
      have e2 : Nat.testBit (2 * k + 1) (j + 1) = Nat.testBit k j := by
        rw [show j + 1 = 1 + j by omega, ← Nat.testBit_shiftRight, hs2]
      rw [h1, e1, Bool.false_xor, e2]
  have hx_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (1 ^^^ (2 * k + 1)) i = Nat.testBit (2 * k) i
    rw [Nat.testBit_xor]
    by_cases hi : i = 0
    · subst hi
      have hm1 : (2 * k + 1) % 2 = 1 := by omega
      have hm2 : (2 * k) % 2 = 0 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hm1, hm2]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hs1 : (2 * k) >>> 1 = k := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have hs2 : (2 * k + 1) >>> 1 = k := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have h1 : Nat.testBit 1 (j + 1) = false := by
        rw [show j + 1 = 1 + j by omega, ← Nat.testBit_shiftRight]
        have h10 : (1 : ℕ) >>> 1 = 0 := rfl
        rw [h10]
        simp
      have e1 : Nat.testBit (2 * k) (j + 1) = Nat.testBit k j := by
        rw [show j + 1 = 1 + j by omega, ← Nat.testBit_shiftRight, hs1]
      have e2 : Nat.testBit (2 * k + 1) (j + 1) = Nat.testBit k j := by
        rw [show j + 1 = 1 + j by omega, ← Nat.testBit_shiftRight, hs2]
      rw [h1, e2, Bool.false_xor, e1]
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · simp only [P10610326971472849406.a, A047293, A047293.P14738419033984554259.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hx_even k, hfloor4, hRhs]
    omega
  · simp only [P10610326971472849406.a, A047293, A047293.P14738419033984554259.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hx_odd k, hfloor4, hRhs]
    omega
