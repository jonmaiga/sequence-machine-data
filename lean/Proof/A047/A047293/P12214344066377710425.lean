import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-floor(or(1, n)/4)` -/
theorem A047293.P12214344066377710425.correct : A047293.P12214344066377710425.Spec := by
  intro n
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k + 1)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1]
        simp
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
    ⟨n / 4, n % 4, Nat.mod_lt n (by norm_num), by omega⟩
  interval_cases r
  · have hlor : Nat.lor 1 (4 * k + 0) = 4 * k + 1 := by
      rw [show 4 * k + 0 = 2 * (2 * k) by ring, hlor_even]
      ring
    have hf : ⌊(((4 * k + 1 : ℕ) : ℚ) / 4)⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hc : ⌈(7 * ((4 * k + 0 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hf2 : ⌊(((14 * (k : ℤ) + 1 : ℤ) : ℚ) / 2)⌋ = 7 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hn1 : 4 * k + 0 + 1 - 1 = 4 * k + 0 := by omega
    simp only [P12214344066377710425.a, A047293, P14738419033984554259.a, SequenceMachineLib.memo_apply, hn1]
    rw [hlor, hf, hc, hf2]
    push_cast
    ring
  · have hlor : Nat.lor 1 (4 * k + 1) = 4 * k + 1 := by
      rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, hlor_odd]
    have hf : ⌊(((4 * k + 1 : ℕ) : ℚ) / 4)⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hc : ⌈(7 * ((4 * k + 1 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 5 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hf2 : ⌊(((14 * (k : ℤ) + 5 : ℤ) : ℚ) / 2)⌋ = 7 * (k : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hn1 : 4 * k + 1 + 1 - 1 = 4 * k + 1 := by omega
    simp only [P12214344066377710425.a, A047293, P14738419033984554259.a, SequenceMachineLib.memo_apply, hn1]
    rw [hlor, hf, hc, hf2]
    push_cast
    ring
  · have hlor : Nat.lor 1 (4 * k + 2) = 4 * k + 3 := by
      rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, hlor_even]
      ring
    have hf : ⌊(((4 * k + 3 : ℕ) : ℚ) / 4)⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hc : ⌈(7 * ((4 * k + 2 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 8 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hf2 : ⌊(((14 * (k : ℤ) + 8 : ℤ) : ℚ) / 2)⌋ = 7 * (k : ℤ) + 4 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hn1 : 4 * k + 2 + 1 - 1 = 4 * k + 2 := by omega
    simp only [P12214344066377710425.a, A047293, P14738419033984554259.a, SequenceMachineLib.memo_apply, hn1]
    rw [hlor, hf, hc, hf2]
    push_cast
    ring
  · have hlor : Nat.lor 1 (4 * k + 3) = 4 * k + 3 := by
      rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, hlor_odd]
    have hf : ⌊(((4 * k + 3 : ℕ) : ℚ) / 4)⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hc : ⌈(7 * ((4 * k + 3 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 12 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hf2 : ⌊(((14 * (k : ℤ) + 12 : ℤ) : ℚ) / 2)⌋ = 7 * (k : ℤ) + 6 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hn1 : 4 * k + 3 + 1 - 1 = 4 * k + 3 := by omega
    simp only [P12214344066377710425.a, A047293, P14738419033984554259.a, SequenceMachineLib.memo_apply, hn1]
    rw [hlor, hf, hc, hf2]
    push_cast
    ring
