import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(xor(2, 4*2*n)/3)` -/
theorem A047399.P9441008063919648479.correct : A047399.P9441008063919648479.Spec := by
  intro n
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have h1 : 3 * (m / 3) ≤ m := by omega
    have h2 : m < 3 * (m / 3) + 3 := by omega
    have h1q : (3 : ℚ) * ((m / 3 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
    have h2q : (m : ℚ) < (3 : ℚ) * ((m / 3 : ℕ) : ℚ) + 3 := by exact_mod_cast h2
    constructor <;> linarith
  have hx : Nat.xor 2 (4 * (2 * n)) = 8 * n + 2 := by
    have harg : 4 * (2 * n) = 8 * n := by ring
    rw [harg]
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (2 ^^^ (8 * n)) i = Nat.testBit (8 * n + 2) i
    by_cases h0 : i = 0
    · subst h0
      rw [Nat.testBit_xor]
      have hm1 : (8 * n) % 2 = 0 := by omega
      have hm2 : (8 * n + 2) % 2 = 0 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hm1, hm2]
    · by_cases h1 : i = 1
      · subst h1
        rw [Nat.testBit_xor]
        have hm0 : (2 : ℕ) / 2 % 2 = 1 := rfl
        have hm1 : (8 * n) / 2 % 2 = 0 := by omega
        have hm2 : (8 * n + 2) / 2 % 2 = 1 := by omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hm0, hm1, hm2]
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = 2 + k := ⟨i - 2, by omega⟩
        rw [Nat.testBit_xor]
        have hs1 : (8 * n) >>> 2 = 2 * n := by
          rw [Nat.shiftRight_eq_div_pow]
          have hpow : (2 : ℕ) ^ 2 = 4 := rfl
          rw [hpow]
          omega
        have hs2 : (8 * n + 2) >>> 2 = 2 * n := by
          rw [Nat.shiftRight_eq_div_pow]
          have hpow : (2 : ℕ) ^ 2 = 4 := rfl
          rw [hpow]
          omega
        have h2f : Nat.testBit 2 (2 + k) = false := by
          rw [← Nat.testBit_shiftRight]
          simp
        have h8 : Nat.testBit (8 * n) (2 + k) = Nat.testBit (2 * n) k := by
          rw [← Nat.testBit_shiftRight, hs1]
        have hR : Nat.testBit (8 * n + 2) (2 + k) = Nat.testBit (2 * n) k := by
          rw [← Nat.testBit_shiftRight, hs2]
        rw [h2f, h8, Bool.false_xor, hR]
  simp only [P9441008063919648479.a, A047399, A047399.P14141221754204852956.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hx, hfloor (8 * n + 2), hfloor n]
  have hnat : (8 * n + 2) / 3 + n / 3 = 3 * n := by omega
  omega
