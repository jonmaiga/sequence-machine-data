import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7+a(n-2)` with `a(0)=1, a(1)=5` -/
theorem A047383.P11420037666262405821.correct : A047383.P11420037666262405821.Spec := by
  show ∀ n, (P11420037666262405821.a n : ℤ) = A047383 (n + 1)
  intro n
  have hR : ∀ k : ℕ, A047383 (k + 1) = ⌈(7 * (k : ℚ) + 2) / 2⌉ := by
    intro k
    simp [A047383, P13166064916328592741.a]
  have ha0 : P11420037666262405821.a 0 = 1 := by
    exact SequenceMachineLib.rec_of_lt [1, 5] _ (by decide)
  have ha1 : P11420037666262405821.a 1 = 5 := by
    exact SequenceMachineLib.rec_of_lt [1, 5] _ (by decide)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 2
    · interval_cases n
      · rw [ha0, hR 0]
        norm_num
      · rw [ha1, hR 1]
        norm_num
    · have hn2 : 2 ≤ n := by omega
      have hrec : P11420037666262405821.a n = 7 + P11420037666262405821.a (n - 2) := by
        unfold P11420037666262405821.a
        rw [@SequenceMachineLib.rec_of_le ℕ (inferInstance) [1, 5] _ n hn2]
        simp [show n - 2 < n by omega]
      have ih2 := ih (n - 2) (by omega)
      have hceil : ∀ y : ℚ, ⌈y + 7⌉ = ⌈y⌉ + 7 := by
        intro y
        simpa using Int.ceil_add_int y (7 : ℤ)
      have hcast : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
        simp [Nat.cast_sub hn2]
      have hx : (7 * (n : ℚ) + 2) / 2 = (7 * ((n - 2 : ℕ) : ℚ) + 2) / 2 + 7 := by
        rw [hcast]
        ring
      rw [hrec]
      push_cast
      rw [ih2, hR (n - 2), hR n, hx, hceil]
      exact add_comm _ _
