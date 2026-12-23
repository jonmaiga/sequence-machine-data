import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(1, 5*n)/4)` -/
theorem A047201.P1400553895706135759.correct : A047201.P1400553895706135759.Spec := by
  intro n
  obtain ⟨q, r, hn, hr⟩ : ∃ q r : ℕ, n = 4 * q + r ∧ r < 4 :=
    ⟨n / 4, n % 4, by omega, by omega⟩
  subst hn
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_or : ∀ k : ℕ, (1 ||| k) = 2 * (k / 2) + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : Nat.testBit (1 ||| k) 0 = true := by simp [Nat.testBit_lor]
      have h2 : Nat.testBit (2 * (k / 2) + 1) 0 = true := by simp <;> omega
      rw [h1, h2]
    | succ i =>
      have d1 : (1 ||| k) / 2 = k / 2 := by simp [hdiv_lor]
      have d2 : (2 * (k / 2) + 1) / 2 = k / 2 := by omega
      simp only [Nat.testBit_succ, d1, d2]
  have hlor : ∀ k : ℕ, Nat.lor 1 k = 2 * (k / 2) + 1 := fun k => hlor_or k
  have hlor_eq : Nat.lor 1 (5 * (4 * q + r)) = 2 * (10 * q + (5 * r) / 2) + 1 := by
    rw [hlor]
    omega
  simp only [P1400553895706135759.a, A047201, A047201.P7922111329250007855.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hlor_eq]
  have hc : ⌈(((2 * (10 * q + (5 * r) / 2) + 1 : ℕ) : ℚ) / 4)⌉ =
      5 * (q : ℤ) + (r : ℤ) + 1 := by
    interval_cases r <;> rw [Int.ceil_eq_iff] <;> push_cast <;> constructor <;> linarith
  have hf : ⌊(((4 * q + r : ℕ) : ℚ) + 4) / 4⌋ = (q : ℤ) + 1 := by
    interval_cases r <;> rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;> linarith
  rw [hc, hf]
  push_cast
  ring
