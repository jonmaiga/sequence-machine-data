import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4^and(1, n+1)]-1` -/
theorem A047204.P5997613089974981188.correct : A047204.P5997613089974981188.Spec := by
  have hland : ∀ m : ℕ, Nat.land 1 m = m % 2 := by
    intro m
    show (1 &&& m) = m % 2
    rw [Nat.land_comm]
    simp
  have hb0 : A047204.P10850442423767892952.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [3]) (step := fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) (n := 0) (by simp)
    simpa [A047204.P10850442423767892952.a] using h
  have hb_succ : ∀ k : ℕ, A047204.P10850442423767892952.a (k + 1) = 5 * ((k : ℤ) + 1 + 1) - A047204.P10850442423767892952.a k - 3 := by
    intro k
    have h := SequenceMachineLib.rec_of_le (seeds := [3]) (step := fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) (n := k + 1) (by simp)
    simpa [A047204.P10850442423767892952.a] using h
  have hb1 : A047204.P10850442423767892952.a 1 = 4 := by
    simpa [hb0] using hb_succ 0
  have hb2 : ∀ k : ℕ, A047204.P10850442423767892952.a (k + 2) = A047204.P10850442423767892952.a k + 5 := by
    intro k
    show A047204.P10850442423767892952.a ((k + 1) + 1) = A047204.P10850442423767892952.a k + 5
    rw [hb_succ (k + 1), hb_succ k]
    push_cast
    ring
  have hS0 : P5997613089974981188.a 0 = 3 := by
    simp [P5997613089974981188.a, P5997613089974981188.f1, Finset.sum_range_succ]
  have hS1 : P5997613089974981188.a 1 = 4 := by
    simp [P5997613089974981188.a, P5997613089974981188.f1, Finset.sum_range_succ]
  have ha : ∀ k : ℕ, P5997613089974981188.a (k + 2) = P5997613089974981188.a k + (P5997613089974981188.f1 (k + 1) : ℤ) + (P5997613089974981188.f1 (k + 2) : ℤ) := by
    intro k
    have hsum : (∑ j ∈ Finset.range (k + 2 + 1), P5997613089974981188.f1 j) = (∑ j ∈ Finset.range (k + 1), P5997613089974981188.f1 j) + P5997613089974981188.f1 (k + 1) + P5997613089974981188.f1 (k + 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [P5997613089974981188.a, SequenceMachineLib.memo_apply, hsum, Nat.cast_add]
    ring
  have hpair : ∀ k : ℕ, P5997613089974981188.f1 (k + 1) + P5997613089974981188.f1 (k + 2) = 5 := by
    intro k
    have hc : (k + 1 + 1) % 2 = 0 ∨ (k + 1 + 1) % 2 = 1 := by omega
    rcases hc with hc | hc
    · have hc2 : (k + 2 + 1) % 2 = 1 := by omega
      simp [P5997613089974981188.f1, hland, hc, hc2]
    · have hc2 : (k + 2 + 1) % 2 = 0 := by omega
      simp [P5997613089974981188.f1, hland, hc, hc2]
  have hpairZ : ∀ k : ℕ, (P5997613089974981188.f1 (k + 1) : ℤ) + (P5997613089974981188.f1 (k + 2) : ℤ) = 5 := by
    intro k
    exact_mod_cast hpair k
  have hA : ∀ n : ℕ, A047204 (n + 1) = A047204.P10850442423767892952.a n := by
    intro n
    simp [A047204]
  have key : ∀ n : ℕ, P5997613089974981188.a n = A047204.P10850442423767892952.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 2
      · have hcases : n = 0 ∨ n = 1 := by omega
        rcases hcases with rfl | rfl
        · rw [hS0, hb0]
        · rw [hS1, hb1]
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        rw [hb2 k, ← ih k (by omega), ha k]
        linarith [hpairZ k]
  intro n
  rw [hA n]
  exact key n
