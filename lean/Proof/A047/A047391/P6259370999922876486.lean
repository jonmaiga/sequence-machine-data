import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047391.P6259370999922876486.correct : A047391.P6259370999922876486.Spec := by
  have hf0 : P6259370999922876486.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [1, 2, 2, 3]) (step := fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [P6259370999922876486.f1] using h
  have hf1 : P6259370999922876486.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [1, 2, 2, 3]) (step := fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [P6259370999922876486.f1] using h
  have hf2 : P6259370999922876486.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [1, 2, 2, 3]) (step := fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [P6259370999922876486.f1] using h
  have hf3 : P6259370999922876486.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [1, 2, 2, 3]) (step := fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [P6259370999922876486.f1] using h
  have hf_step : ∀ n, 4 ≤ n → P6259370999922876486.f1 n = P6259370999922876486.f1 (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) (seeds := [1, 2, 2, 3]) (step := fun n f1 => f1 (n - 3)) (n := n) (by simpa using hn)
    have hlt : n - 3 < n := by omega
    simpa [P6259370999922876486.f1, hlt] using h
  have hf_form : ∀ n, 1 ≤ n → P6259370999922876486.f1 n = if n % 3 = 0 then 3 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1
      by_cases hn : n < 4
      · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
      · have hih := ih (n - 3) (by omega) (by omega)
        have hmod : (n - 3) % 3 = n % 3 := by omega
        rw [hf_step n (by omega), hih, hmod]
  have hf_triple : ∀ m, P6259370999922876486.f1 (m + 1) + P6259370999922876486.f1 (m + 2) + P6259370999922876486.f1 (m + 3) = 7 := by
    intro m
    have e1 := hf_form (m + 1) (by omega)
    have e2 := hf_form (m + 2) (by omega)
    have e3 := hf_form (m + 3) (by omega)
    rw [e1, e2, e3]
    have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · have h1 : (m + 1) % 3 = 1 := by omega
      have h2 : (m + 2) % 3 = 2 := by omega
      have h3 : (m + 3) % 3 = 0 := by omega
      simp [h1, h2, h3]
    · have h1 : (m + 1) % 3 = 2 := by omega
      have h2 : (m + 2) % 3 = 0 := by omega
      have h3 : (m + 3) % 3 = 1 := by omega
      simp [h1, h2, h3]
    · have h1 : (m + 1) % 3 = 0 := by omega
      have h2 : (m + 2) % 3 = 1 := by omega
      have h3 : (m + 3) % 3 = 2 := by omega
      simp [h1, h2, h3]
  have ha_step : ∀ m, P6259370999922876486.a (m + 3) = P6259370999922876486.a m + 7 := by
    intro m
    have hsum : P6259370999922876486.a (m + 3) = P6259370999922876486.a m + (P6259370999922876486.f1 (m + 1) + P6259370999922876486.f1 (m + 2) + P6259370999922876486.f1 (m + 3)) := by
      simp only [P6259370999922876486.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
      ring
    rw [hsum, hf_triple m]
  have hRHS : ∀ n, A047391 (n + 1) = (n : ℤ) + ⌊((4 * (n + 1) : ℤ) - 1 : ℚ) / 3⌋ := by
    intro n
    simp [A047391, A047391.P4342711291905320168.a]
  have hmain : ∀ n, (P6259370999922876486.a n : ℤ) = A047391 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n <;> norm_num [hRHS, P6259370999922876486.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have hih := ih m (by omega)
        rw [ha_step m]
        push_cast
        rw [hih, hRHS m, hRHS (m + 3)]
        have heq : ((↑((4 * (((m + 3 : ℕ) : ℤ) + 1) : ℤ)) - 1) / 3 : ℚ) =
            ((↑((4 * ((m : ℤ) + 1) : ℤ)) - 1) / 3 : ℚ) + ((4 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [heq, Int.floor_add_intCast]
        push_cast
        ring
  intro n
  exact hmain n
