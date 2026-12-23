import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, n²%3)]-1` -/
theorem A047249.P18324384300103431057.correct : A047249.P18324384300103431057.Spec := by
  have hRHS : ∀ n : ℕ, A047249 (n + 1) =
      A047249.P13199548698468958868.a n := by
    intro n
    simp only [A047249, Nat.add_sub_cancel]
  have hf3 : ∀ k : ℕ, P18324384300103431057.f1 (k + 3) =
      P18324384300103431057.f1 k := by
    intro k
    have hmod : (k + 3) ^ 2 % 3 = k ^ 2 % 3 := by
      have h1 : (k + 3) % 3 = k % 3 := by omega
      rw [Nat.pow_mod, Nat.pow_mod, h1, Nat.mod_mod]
      exact (Nat.pow_mod k 2 3).symm
    simp only [P18324384300103431057.f1, SequenceMachineLib.memo_apply, hmod]
  have ha_step : ∀ k : ℕ, P18324384300103431057.a (k + 1) =
      P18324384300103431057.a k + (P18324384300103431057.f1 (k + 1) : ℤ) := by
    intro k
    simp only [P18324384300103431057.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have ha_rec : ∀ k : ℕ, P18324384300103431057.a (k + 4) =
      P18324384300103431057.a (k + 3) + P18324384300103431057.a (k + 1) -
        P18324384300103431057.a k := by
    intro k
    have hstep1 := ha_step (k + 3)
    have hstep2 := ha_step k
    have hf := hf3 (k + 1)
    have e400 : k + 4 = k + 3 + 1 := by ring
    have e413 : k + 1 + 3 = k + 4 := by ring
    rw [← e400] at hstep1
    rw [e413] at hf
    have hfZ : (P18324384300103431057.f1 (k + 4) : ℤ) =
        (P18324384300103431057.f1 (k + 1) : ℤ) := by exact_mod_cast hf
    linarith
  have hR_rec : ∀ k : ℕ, A047249.P13199548698468958868.a (k + 4) =
      A047249.P13199548698468958868.a (k + 3) +
        A047249.P13199548698468958868.a (k + 1) -
        A047249.P13199548698468958868.a k := by
    intro k
    have hlen : ([(3 : ℤ), 4, 5, 9].length) ≤ k + 4 := by
      show 4 ≤ k + 4
      omega
    simp only [A047249.P13199548698468958868.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    have e1 : k + 4 - 1 = k + 3 := by omega
    have e2 : k + 4 - 3 = k + 1 := by omega
    have e3 : k + 4 - 4 = k := by omega
    simp [e1, e2, e3, show k + 3 < k + 4 by omega,
      show k + 1 < k + 4 by omega, show k < k + 4 by omega]
  intro n
  rw [hRHS n]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n
      · have h1 : P18324384300103431057.a 0 = 3 := by
          norm_num [P18324384300103431057.a, P18324384300103431057.f1,
            Finset.sum_range_succ]
        have h2 : A047249.P13199548698468958868.a 0 = 3 := by
          simp only [A047249.P13199548698468958868.a]
          rw [SequenceMachineLib.rec_of_lt _ _
            (show (0 : ℕ) < ([(3 : ℤ), 4, 5, 9].length) by decide)]
          decide
        rw [h1, h2]
      · have h1 : P18324384300103431057.a 1 = 4 := by
          norm_num [P18324384300103431057.a, P18324384300103431057.f1,
            Finset.sum_range_succ]
        have h2 : A047249.P13199548698468958868.a 1 = 4 := by
          simp only [A047249.P13199548698468958868.a]
          rw [SequenceMachineLib.rec_of_lt _ _
            (show (1 : ℕ) < ([(3 : ℤ), 4, 5, 9].length) by decide)]
          decide
        rw [h1, h2]
      · have h1 : P18324384300103431057.a 2 = 5 := by
          norm_num [P18324384300103431057.a, P18324384300103431057.f1,
            Finset.sum_range_succ]
        have h2 : A047249.P13199548698468958868.a 2 = 5 := by
          simp only [A047249.P13199548698468958868.a]
          rw [SequenceMachineLib.rec_of_lt _ _
            (show (2 : ℕ) < ([(3 : ℤ), 4, 5, 9].length) by decide)]
          decide
        rw [h1, h2]
      · have h1 : P18324384300103431057.a 3 = 9 := by
          norm_num [P18324384300103431057.a, P18324384300103431057.f1,
            Finset.sum_range_succ]
        have h2 : A047249.P13199548698468958868.a 3 = 9 := by
          simp only [A047249.P13199548698468958868.a]
          rw [SequenceMachineLib.rec_of_lt _ _
            (show (3 : ℕ) < ([(3 : ℤ), 4, 5, 9].length) by decide)]
          decide
        rw [h1, h2]
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [ha_rec k, hR_rec k, ih (k + 3) (by omega), ih (k + 1) (by omega),
        ih k (by omega)]
