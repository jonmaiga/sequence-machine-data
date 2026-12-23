import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(xor(1, 2*n)+(n-1)/3)` -/
theorem A047390.P14173691513670160017.correct : A047390.P14173691513670160017.Spec := by
  intro n
  have hx : Nat.xor 1 (2 * n) = 2 * n + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (1 ^^^ (2 * n)) i = Nat.testBit (2 * n + 1) i
    rw [Nat.testBit_xor]
    by_cases hi : i = 0
    · subst hi
      have hm1 : (2 * n) % 2 = 0 := by omega
      have hm2 : (2 * n + 1) % 2 = 1 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hm1, hm2]
    · obtain ⟨k, rfl⟩ : ∃ k, i = 1 + k := ⟨i - 1, by omega⟩
      have h1f : Nat.testBit 1 (1 + k) = false := by
        rw [← Nat.testBit_shiftRight]
        simp
      have hs1 : (2 * n) >>> 1 = n := by
        rw [Nat.shiftRight_eq_div_pow]
        have hpow : (2 : ℕ) ^ 1 = 2 := rfl
        rw [hpow]
        omega
      have hs2 : (2 * n + 1) >>> 1 = n := by
        rw [Nat.shiftRight_eq_div_pow]
        have hpow : (2 : ℕ) ^ 1 = 2 := rfl
        rw [hpow]
        omega
      have hA : Nat.testBit (2 * n) (1 + k) = Nat.testBit n k := by
        rw [← Nat.testBit_shiftRight, hs1]
      have hB : Nat.testBit (2 * n + 1) (1 + k) = Nat.testBit n k := by
        rw [← Nat.testBit_shiftRight, hs2]
      rw [h1f, hA, hB]
      simp
  have key : ∀ m : ℕ, ⌊(((2 * m + 1 : ℕ) : ℚ) + (((m : ℚ) - 1) / 3))⌋ = 2 * (m : ℤ) + ⌈(m : ℚ) / 3⌉ := by
    intro m
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
      have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
      omega
    rcases hmod with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
      have hf : ⌊(((2 * (3 * k) + 1 : ℕ) : ℚ) + ((((3 * k : ℕ) : ℚ) - 1) / 3))⌋ = 7 * (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hc : ⌈(((3 * k : ℕ) : ℚ) / 3)⌉ = (k : ℤ) := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hf, hc]
      push_cast
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
      have hf : ⌊(((2 * (3 * k + 1) + 1 : ℕ) : ℚ) + ((((3 * k + 1 : ℕ) : ℚ) - 1) / 3))⌋ = 7 * (k : ℤ) + 3 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hc : ⌈(((3 * k + 1 : ℕ) : ℚ) / 3)⌉ = (k : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hf, hc]
      push_cast
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
      have hf : ⌊(((2 * (3 * k + 2) + 1 : ℕ) : ℚ) + ((((3 * k + 2 : ℕ) : ℚ) - 1) / 3))⌋ = 7 * (k : ℤ) + 5 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hc : ⌈(((3 * k + 2 : ℕ) : ℚ) / 3)⌉ = (k : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hf, hc]
      push_cast
      ring
  have H := key n
  simp only [P14173691513670160017.a, A047390, A047390.P16633236360033250436.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hx]
  push_cast at H ⊢
  exact H
