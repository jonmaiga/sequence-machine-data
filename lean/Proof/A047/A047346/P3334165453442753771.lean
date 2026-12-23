import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(1, 7*n)/2)` -/
theorem A047346.P3334165453442753771.correct : A047346.P3334165453442753771.Spec := by
  intro n
  obtain ⟨q, r, hn, hr⟩ : ∃ q r : ℕ, n = 2 * q + r ∧ r < 2 :=
    ⟨n / 2, n % 2, by omega, by omega⟩
  subst hn
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_even_or : ∀ k : ℕ, (1 ||| 7 * (2 * k)) = 7 * (2 * k) + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : Nat.testBit (1 ||| 7 * (2 * k)) 0 = true := by
        simp [Nat.testBit_lor]
      have h2 : Nat.testBit (7 * (2 * k) + 1) 0 = true := by
        simp
        omega
      rw [h1, h2]
    | succ i =>
      have d1 : (1 ||| 7 * (2 * k)) / 2 = 7 * k := by
        have e : (7 * (2 * k)) / 2 = 7 * k := by omega
        simp [hdiv_lor, e]
      have d2 : (7 * (2 * k) + 1) / 2 = 7 * k := by omega
      simp only [Nat.testBit_succ, d1, d2]
  have hlor_odd_or : ∀ k : ℕ, (1 ||| 7 * (2 * k + 1)) = 7 * (2 * k + 1) := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : Nat.testBit (1 ||| 7 * (2 * k + 1)) 0 = true := by
        simp [Nat.testBit_lor]
      have h2 : Nat.testBit (7 * (2 * k + 1)) 0 = true := by
        simp
        omega
      rw [h1, h2]
    | succ i =>
      have d1 : (1 ||| 7 * (2 * k + 1)) / 2 = 7 * k + 3 := by
        have e : (7 * (2 * k + 1)) / 2 = 7 * k + 3 := by omega
        simp [hdiv_lor, e]
      have d2 : (7 * (2 * k + 1)) / 2 = 7 * k + 3 := by omega
      simp only [Nat.testBit_succ, d1, d2]
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (7 * (2 * k)) = 7 * (2 * k) + 1 :=
    fun k => hlor_even_or k
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (7 * (2 * k + 1)) = 7 * (2 * k + 1) :=
    fun k => hlor_odd_or k
  interval_cases r
  · simp only [P3334165453442753771.a, A047346, A047346.P15338646507102872476.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel, add_zero]
    rw [hlor_even q]
    have hc : ⌈((7 * (2 * q) + 1 : ℕ) : ℚ) / 2⌉ = 7 * (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hc]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · simp only [P3334165453442753771.a, A047346, A047346.P15338646507102872476.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hlor_odd q]
    have hc : ⌈((7 * (2 * q + 1) : ℕ) : ℚ) / 2⌉ = 7 * (q : ℤ) + 4 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hc]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
