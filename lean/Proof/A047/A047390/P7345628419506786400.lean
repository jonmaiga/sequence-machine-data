import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-3)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=5, a(3)=7` -/
theorem A047390.P7345628419506786400.correct : A047390.P7345628419506786400.Spec := by
  intro n
  have ceil_formula : ∀ m : ℕ, ⌈(m : ℚ) / 3⌉ = (((m + 2) / 3 : ℕ) : ℤ) := by
    intro m
    generalize hq : (m + 2) / 3 = q
    have h1 : m ≤ 3 * q := by omega
    have h2 : 3 * q ≤ m + 2 := by omega
    rw [Int.ceil_eq_iff]
    have h1Q : (m : ℚ) ≤ 3 * (q : ℚ) := by exact_mod_cast h1
    have h2Q : (3 : ℚ) * (q : ℚ) ≤ (m : ℚ) + 2 := by exact_mod_cast h2
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hRHS : A047390 (n + 1) = (2 * (n : ℤ)) + ⌈(n : ℚ) / 3⌉ := by
    simp [A047390, P16633236360033250436.a]
  rw [hRHS]
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 4
  · have seed0 : P7345628419506786400.a 0 = 0 := by
      have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 5, 7]
        (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) (n := 0) (by decide)
      simpa [P7345628419506786400.a] using h
    have seed1 : P7345628419506786400.a 1 = 3 := by
      have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 5, 7]
        (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) (n := 1) (by decide)
      simpa [P7345628419506786400.a] using h
    have seed2 : P7345628419506786400.a 2 = 5 := by
      have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 5, 7]
        (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) (n := 2) (by decide)
      simpa [P7345628419506786400.a] using h
    have seed3 : P7345628419506786400.a 3 = 7 := by
      have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 5, 7]
        (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) (n := 3) (by decide)
      simpa [P7345628419506786400.a] using h
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [seed0, ceil_formula 0]; norm_num
    · rw [seed1, ceil_formula 1]; norm_num
    · rw [seed2, ceil_formula 2]; norm_num
    · rw [seed3, ceil_formula 3]; norm_num
  · have hge : 4 ≤ n := by omega
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    have step_eq : P7345628419506786400.a n =
        P7345628419506786400.a (n - 1) + P7345628419506786400.a (n - 3) -
          P7345628419506786400.a (n - 4) := by
      have hrec := SequenceMachineLib.rec_of_le (α := ℤ) [0, 3, 5, 7]
        (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) (n := n) (by simpa using hge)
      simpa [P7345628419506786400.a, h1, h3, h4] using hrec
    rw [step_eq, ih (n - 1) h1, ih (n - 3) h3, ih (n - 4) h4,
      ceil_formula n, ceil_formula (n - 1), ceil_formula (n - 3), ceil_formula (n - 4)]
    omega
