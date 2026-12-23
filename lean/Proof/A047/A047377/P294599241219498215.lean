import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(2*n-xor(1, n+1)/4)` -/
theorem A047377.P294599241219498215.correct : A047377.P294599241219498215.Spec := by
  intro n
  have xor_odd : ∀ m : ℕ, Nat.xor 1 (2 * m + 1) = 2 * m := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * m + 1) (i + 1) = Nat.testBit m i := by
        rw [Nat.testBit_succ, show (2 * m + 1) / 2 = m by omega]
      have ht2 : Nat.testBit (2 * m) (i + 1) = Nat.testBit m i := by
        rw [Nat.testBit_succ, show (2 * m) / 2 = m by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  have xor_even : ∀ m : ℕ, Nat.xor 1 (2 * m) = 2 * m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * m) (i + 1) = Nat.testBit m i := by
        rw [Nat.testBit_succ, show (2 * m) / 2 = m by omega]
      have htr : Nat.testBit (2 * m + 1) (i + 1) = Nat.testBit m i := by
        rw [Nat.testBit_succ, show (2 * m + 1) / 2 = m by omega]
      simp [Nat.testBit_xor, ht1, htm, htr]
  simp only [P294599241219498215.a, A047377,
    A047377.P13747638712742402340.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
    have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
    omega
  rcases hc with h | h | h | h
  · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
    subst hk
    have hx : Nat.xor 1 (4 * k + 1) = 4 * k := by
      rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, xor_odd]
      ring
    rw [hx]
    unfold SequenceMachineLib.roundAway
    split_ifs with hnonneg
    · have h1 : ⌊((4 * k : ℕ) : ℚ) / 2⌋ = 2 * (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have h2 : ⌊(((4 * k : ℕ) : ℤ) - 2 : ℚ) / 4⌋ = (k : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have h3 : ⌊2 * ((4 * k : ℕ) : ℚ) - ((4 * k : ℕ) : ℚ) / 4 + 1 / 2⌋ =
          7 * (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [h3, h1, h2]
      push_cast
      ring
    · exfalso
      have hkq : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
      push_neg at hnonneg
      push_cast at hnonneg
      linarith
  · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    subst hk
    have hx : Nat.xor 1 (4 * k + 1 + 1) = 4 * k + 3 := by
      rw [show 4 * k + 1 + 1 = 2 * (2 * k + 1) by ring, xor_even]
      ring
    rw [hx]
    unfold SequenceMachineLib.roundAway
    split_ifs with hnonneg
    · have h1 : ⌊((4 * k + 1 : ℕ) : ℚ) / 2⌋ = 2 * (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have h2 : ⌊(((4 * k + 1 : ℕ) : ℤ) - 2 : ℚ) / 4⌋ = (k : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have h3 : ⌊2 * ((4 * k + 1 : ℕ) : ℚ) - ((4 * k + 3 : ℕ) : ℚ) / 4 + 1 / 2⌋ =
          7 * (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [h3, h1, h2]
      push_cast
      ring
    · exfalso
      have hkq : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
      push_neg at hnonneg
      push_cast at hnonneg
      linarith
  · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    subst hk
    have hx : Nat.xor 1 (4 * k + 2 + 1) = 4 * k + 2 := by
      rw [show 4 * k + 2 + 1 = 2 * (2 * k + 1) + 1 by ring, xor_odd]
      ring
    rw [hx]
    unfold SequenceMachineLib.roundAway
    split_ifs with hnonneg
    · have h1 : ⌊((4 * k + 2 : ℕ) : ℚ) / 2⌋ = 2 * (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have h2 : ⌊(((4 * k + 2 : ℕ) : ℤ) - 2 : ℚ) / 4⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have h3 : ⌊2 * ((4 * k + 2 : ℕ) : ℚ) - ((4 * k + 2 : ℕ) : ℚ) / 4 + 1 / 2⌋ =
          7 * (k : ℤ) + 4 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [h3, h1, h2]
      push_cast
      ring
    · exfalso
      have hkq : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
      push_neg at hnonneg
      push_cast at hnonneg
      linarith
  · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    subst hk
    have hx : Nat.xor 1 (4 * k + 3 + 1) = 4 * k + 5 := by
      rw [show 4 * k + 3 + 1 = 2 * (2 * k + 2) by ring, xor_even]
      ring
    rw [hx]
    unfold SequenceMachineLib.roundAway
    split_ifs with hnonneg
    · have h1 : ⌊((4 * k + 3 : ℕ) : ℚ) / 2⌋ = 2 * (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have h2 : ⌊(((4 * k + 3 : ℕ) : ℤ) - 2 : ℚ) / 4⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have h3 : ⌊2 * ((4 * k + 3 : ℕ) : ℚ) - ((4 * k + 5 : ℕ) : ℚ) / 4 + 1 / 2⌋ =
          7 * (k : ℤ) + 5 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [h3, h1, h2]
      push_cast
      ring
    · exfalso
      have hkq : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
      push_neg at hnonneg
      push_cast at hnonneg
      linarith
