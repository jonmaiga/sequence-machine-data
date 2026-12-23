import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3+n%2]-2` -/
theorem A047383.P14645031771364623468.correct : A047383.P14645031771364623468.Spec := by
  unfold P14645031771364623468.Spec
  have hA : ∀ m : ℕ, A047383 (m + 1) = ⌈(7 * (m : ℚ) + 2) / 2⌉ := by
    intro m
    simp only [A047383, A047383.P13166064916328592741.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hstep : ∀ m : ℕ, P14645031771364623468.a (m + 1) =
      P14645031771364623468.a m + (((3 + (m + 1) % 2 : ℕ)) : ℤ) := by
    intro m
    simp only [P14645031771364623468.a, P14645031771364623468.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    push_cast
    ring
  intro n
  induction n with
  | zero =>
    simp [P14645031771364623468.a, P14645031771364623468.f1, hA 0]
  | succ n ih =>
    rw [hstep n, ih, hA n, hA (n + 1)]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h1 : (n + 1) % 2 = 1 := by omega
      rw [h1]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k := ⟨n / 2, by omega⟩
      subst hk
      have c1 : ⌈(7 * (((2 * k : ℕ)) : ℚ) + 2) / 2⌉ = 7 * (k : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]
        refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
      have c2 : ⌈(7 * (((2 * k + 1 : ℕ)) : ℚ) + 2) / 2⌉ = 7 * (k : ℤ) + 5 := by
        rw [Int.ceil_eq_iff]
        refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
      rw [c1, c2]
      push_cast
      ring
    · have h1 : (n + 1) % 2 = 0 := by omega
      rw [h1]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      subst hk
      have c1 : ⌈(7 * (((2 * k + 1 : ℕ)) : ℚ) + 2) / 2⌉ = 7 * (k : ℤ) + 5 := by
        rw [Int.ceil_eq_iff]
        refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
      have c2 : ⌈(7 * (((2 * k + 1 + 1 : ℕ)) : ℚ) + 2) / 2⌉ = 7 * (k : ℤ) + 8 := by
        rw [Int.ceil_eq_iff]
        refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
      rw [c1, c2]
      push_cast
      ring
