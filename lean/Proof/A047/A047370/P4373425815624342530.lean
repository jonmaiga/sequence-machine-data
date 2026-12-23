import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*floor(n/3)+2^(n%3)+1` -/
theorem A047370.P4373425815624342530.correct : A047370.P4373425815624342530.Spec := by
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  simp only [P4373425815624342530.a, SequenceMachineLib.memo_apply, A047370,
    A047370.P11008166849489389461.a, Nat.add_sub_cancel]
  by_cases hn : n < 4
  · interval_cases n <;> norm_num [SequenceMachineLib.rec_of_lt]
  · have hn4 : 4 ≤ n := by omega
    have hlen : ([2, 3, 5, 9] : List ℤ).length ≤ n := by
      show 4 ≤ n
      omega
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    rw [if_pos h1, if_pos h3, if_pos h4]
    have e1 := ih (n - 1) (by omega)
    have e3 := ih (n - 3) (by omega)
    have e4 := ih (n - 4) (by omega)
    simp only [P4373425815624342530.a, SequenceMachineLib.memo_apply, A047370,
      A047370.P11008166849489389461.a, Nat.add_sub_cancel] at e1 e3 e4
    rw [← e1, ← e3, ← e4]
    have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
      intro m
      rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast]
      constructor
      · have h : 3 * (m / 3) ≤ m := by omega
        have hq : (3 : ℚ) * ((m / 3 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
        linarith
      · have h : m < 3 * (m / 3 + 1) := by omega
        have hq : (m : ℚ) < (3 : ℚ) * (((m / 3 : ℕ) : ℚ) + 1) := by exact_mod_cast h
        linarith
    simp only [hfloor]
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hr | hr | hr
    · rw [hr, show (n - 1) % 3 = 2 by omega, show (n - 3) % 3 = 0 by omega,
        show (n - 4) % 3 = 2 by omega]
      omega
    · rw [hr, show (n - 1) % 3 = 0 by omega, show (n - 3) % 3 = 1 by omega,
        show (n - 4) % 3 = 0 by omega]
      omega
    · rw [hr, show (n - 1) % 3 = 1 by omega, show (n - 3) % 3 = 2 by omega,
        show (n - 4) % 3 = 1 by omega]
      omega
