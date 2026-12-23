import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, n)]-3` -/
theorem A047217.P16124596733173104666.correct : A047217.P16124596733173104666.Spec := by
  have hgcd_eq : ∀ k : ℕ, Nat.gcd 3 k = if k % 3 = 0 then 3 else 1 := by
    intro k
    have hlt : k % 3 < 3 := by omega
    rw [Nat.gcd_rec]
    by_cases h : k % 3 = 0
    · rw [if_pos h, h]
      norm_num
    · rw [if_neg h]
      have hcases : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hcases with h1 | h1 <;> rw [h1] <;> norm_num
  have hf : ∀ j : ℕ, P16124596733173104666.f1 j = Nat.gcd 3 j := by
    intro j
    simp only [P16124596733173104666.f1, SequenceMachineLib.memo_apply]
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P16124596733173104666.f1 j) = n + 3 + 2 * (n / 3) := by
    intro n
    induction n with
    | zero => simp [hf, hgcd_eq]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1), hgcd_eq (k + 1)]
      by_cases h0 : (k + 1) % 3 = 0
      · rw [if_pos h0]
        have hdiv : (k + 1) / 3 = k / 3 + 1 := by omega
        omega
      · rw [if_neg h0]
        have hdiv : (k + 1) / 3 = k / 3 := by omega
        omega
  intro n
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : (n / 3) * 3 ≤ n := by omega
    have h2 : n < (n / 3 + 1) * 3 := by omega
    have h1q : (((n / 3 : ℕ) : ℤ) : ℚ) * 3 ≤ (n : ℚ) := by exact_mod_cast h1
    have h2q : (n : ℚ) < ((((n / 3 : ℕ) : ℤ) : ℚ) + 1) * 3 := by exact_mod_cast h2
    constructor <;> linarith
  have hR : A047217 (n + 1) = (n : ℤ) + 2 * ⌊(n : ℚ) / 3⌋ := by
    simp [A047217, A047217.P5680528817059073200.a]
  rw [hR, hfloor]
  simp only [P16124596733173104666.a, SequenceMachineLib.memo_apply, hsum n]
  push_cast
  ring
