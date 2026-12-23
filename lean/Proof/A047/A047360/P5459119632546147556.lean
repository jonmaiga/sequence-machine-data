import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=8` -/
theorem A047360.P5459119632546147556.correct : A047360.P5459119632546147556.Spec := by
  intro n
  have hf : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    have hz : ((((m / 3 : ℕ) : ℤ)) : ℚ) = ((m / 3 : ℕ) : ℚ) := by
      simp only [Int.cast_natCast]
    rw [Int.floor_eq_iff, hz]
    constructor
    · have h1 : 3 * (m / 3) ≤ m := by omega
      have h1q : (3 : ℚ) * ((m / 3 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
      linarith
    · have h2 : m < 3 * (m / 3 + 1) := by omega
      have h2q : (m : ℚ) < ((3 * (m / 3 + 1) : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at h2q
      linarith
  have hRHS : ∀ m : ℕ, A047360 (m + 1) = 4 * ⌊(m : ℚ) / 3⌋ + ((m : ℤ) + 1) := by
    intro m
    simp [A047360, A047360.P1163644791764173806.a]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [P5459119632546147556.a, SequenceMachineLib.rec_of_lt, hRHS, hf]
    · have hn4 : 4 ≤ n := by omega
      have hL : P5459119632546147556.a n = P5459119632546147556.a (n - 1) + P5459119632546147556.a (n - 3) - P5459119632546147556.a (n - 4) := by
        unfold P5459119632546147556.a
        rw [SequenceMachineLib.rec_of_le ([1, 2, 3, 8] : List ℤ) _ (by simpa using hn4)]
        have h1 : n - 1 < n := by omega
        have h3 : n - 3 < n := by omega
        have h4 : n - 4 < n := by omega
        simp [h1, h3, h4]
      rw [hL, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega), hRHS n, hRHS (n - 1), hRHS (n - 3), hRHS (n - 4)]
      simp only [hf]
      omega
