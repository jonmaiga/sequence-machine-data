import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(1, or(1, 3*n))` -/
theorem A047238.P17299127484372546281.correct : A047238.P17299127484372546281.Spec := by
  intro n
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hdiv_xor : ∀ a b : ℕ, (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, ← Nat.testBit_succ]
  have hlor : ∀ k r : ℕ, r < 2 → Nat.lor 1 (2 * k + r) = 2 * k + 1 := by
    intro k r hr
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor] <;> try constructor <;> omega
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := by omega
      have d2 : (2 * k + r) / 2 = k := by omega
      have d3 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_succ, Nat.testBit_lor, hdiv_lor, d1, d2, d3]
  have hxor : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      have d3 : (2 * k) / 2 = k := by omega
      simp [Nat.testBit_succ, Nat.testBit_xor, hdiv_xor, d1, d2, d3]
  have ha : P17299127484372546281.a n = Nat.xor 1 (Nat.lor 1 (3 * n)) := by
    simp [P17299127484372546281.a]
  have hR : A047238 (n + 1) = 2 * ⌊(3 * (n : ℚ)) / 2⌋ := by
    simp [A047238, A047238.P14260397073045125418.a]
  obtain ⟨k, r, hn, hr⟩ : ∃ k r : ℕ, n = 2 * k + r ∧ r < 2 :=
    ⟨n / 2, n % 2, by omega, by omega⟩
  have h3 : 3 * (2 * k + r) = 2 * (3 * k + r) + r := by ring
  have hfloor : ⌊(3 * (((2 * k + r : ℕ) : ℚ))) / 2⌋ = (((3 * k + r : ℕ)) : ℤ) := by
    have hrq : (r : ℚ) < 2 := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [ha, hR, hn, h3, hlor (3 * k + r) r hr, hxor (3 * k + r), hfloor]
  push_cast
  ring
