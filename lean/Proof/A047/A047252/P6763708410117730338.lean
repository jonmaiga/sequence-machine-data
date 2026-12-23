import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((6*(n+1)-3)/5)` -/
theorem A047252.P6763708410117730338.correct : A047252.P6763708410117730338.Spec := by
  have hfloor : ∀ k : ℕ, P6763708410117730338.a k = (((6 * k + 3) / 5 : ℕ) : ℤ) := by
    intro k
    simp only [P6763708410117730338.a, SequenceMachineLib.memo_apply]
    have harg : ((6 * (k + 1) : ℤ) - 3 : ℚ) / 5 = ((6 * k + 3 : ℕ) : ℚ) / 5 := by
      push_cast
      ring
    rw [harg, Int.floor_eq_iff, le_div_iff₀ (by norm_num : (0 : ℚ) < 5), div_lt_iff₀ (by norm_num : (0 : ℚ) < 5)]
    constructor
    · norm_cast
      omega
    · norm_cast
      omega
  have harith : ∀ m : ℕ, (6 * m + 33) / 5 + (6 * m + 9) / 5 = (6 * m + 39) / 5 + (6 * m + 3) / 5 := by
    intro m
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ m = 5 * q + r :=
      ⟨m / 5, m % 5, Nat.mod_lt m (by norm_num), by omega⟩
    have hdiv : ∀ c : ℕ, (6 * (5 * q + r) + c) / 5 = 6 * q + (6 * r + c) / 5 := by
      intro c
      omega
    rw [hdiv 33, hdiv 9, hdiv 39, hdiv 3]
    interval_cases r <;> norm_num <;> omega
  have key : ∀ n : ℕ, A047252.P1494296195459283499.a n = (((6 * n + 3) / 5 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · have hr := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := n) (by simp; omega)
        simp only [A047252.P1494296195459283499.a]
        rw [hr]
        interval_cases n <;> rfl
      · have hn6 : 6 ≤ n := by omega
        have hr := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := n) (by simp; omega)
        have hstep : A047252.P1494296195459283499.a n = A047252.P1494296195459283499.a (n - 1) + A047252.P1494296195459283499.a (n - 5) - A047252.P1494296195459283499.a (n - 6) := by
          simp only [A047252.P1494296195459283499.a]
          rw [hr]
          dsimp only []
          rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        rw [hstep, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        have hnat := harith (n - 6)
        have e1 : 6 * (n - 6) + 33 = 6 * (n - 1) + 3 := by omega
        have e2 : 6 * (n - 6) + 9 = 6 * (n - 5) + 3 := by omega
        have e4 : 6 * (n - 6) + 39 = 6 * n + 3 := by omega
        rw [e1, e2, e4] at hnat
        have hcast : (((6 * (n - 1) + 3) / 5 : ℕ) : ℤ) + (((6 * (n - 5) + 3) / 5 : ℕ) : ℤ) =
            (((6 * n + 3) / 5 : ℕ) : ℤ) + (((6 * (n - 6) + 3) / 5 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        omega
  intro n
  rw [hfloor n]
  show (((6 * n + 3) / 5 : ℕ) : ℤ) = A047252.P1494296195459283499.a n
  exact (key n).symm
