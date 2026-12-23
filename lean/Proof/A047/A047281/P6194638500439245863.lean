import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[C(3, n%3)]-1` -/
theorem A047281.P6194638500439245863.correct : A047281.P6194638500439245863.Spec := by
  intro n
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 3 by norm_num)]
      have h1n : (m / 3) * 3 ≤ m := by omega
      exact_mod_cast h1n
    · rw [div_lt_iff₀ (show (0 : ℚ) < 3 by norm_num)]
      have h2n : m < (m / 3 + 1) * 3 := by omega
      exact_mod_cast h2n
  have hRHS : ∀ m : ℕ, A047281 (m + 1) =
      3 * (m : ℤ) - 2 * ((m / 3 : ℕ) : ℤ) := by
    intro m
    simp [A047281, A047281.P516580499956932432.a, hfloor]
  induction n with
  | zero =>
      rw [hRHS 0]
      simp [P6194638500439245863.a, P6194638500439245863.f1]
  | succ n ih =>
      have hsum : P6194638500439245863.a (n + 1) =
          P6194638500439245863.a n + (P6194638500439245863.f1 (n + 1) : ℤ) := by
        simp only [P6194638500439245863.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
        push_cast
        ring
      have hf : P6194638500439245863.f1 (n + 1) = Nat.choose 3 ((n + 1) % 3) := by
        simp [P6194638500439245863.f1]
      have hmod : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
      rcases hmod with h | h | h
      · have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
        have hfval : P6194638500439245863.f1 (n + 1) = 1 := by
          rw [hf, h]; decide
        rw [hsum, ih, hRHS (n + 1), hRHS n, hfval, hdiv]
        push_cast
        ring
      · have hdiv : (n + 1) / 3 = n / 3 := by omega
        have hfval : P6194638500439245863.f1 (n + 1) = 3 := by
          rw [hf, h]; decide
        rw [hsum, ih, hRHS (n + 1), hRHS n, hfval, hdiv]
        push_cast
        ring
      · have hdiv : (n + 1) / 3 = n / 3 := by omega
        have hfval : P6194638500439245863.f1 (n + 1) = 3 := by
          rw [hf, h]; decide
        rw [hsum, ih, hRHS (n + 1), hRHS n, hfval, hdiv]
        push_cast
        ring
