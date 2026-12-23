import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(and(1, n)-2)²]-1` -/
theorem A047204.P17319659418470656179.correct : A047204.P17319659418470656179.Spec := by
  unfold A047204.P17319659418470656179.Spec
  intro n
  have hland1 : ∀ m, Nat.land 1 m = m % 2 := by
    intro m
    first
      | exact Nat.land_one_left m
      | exact Nat.land_one_right m
      | omega
      | simp
      | simp [Nat.land_comm]
  have hf_even : ∀ k, A047204.P17319659418470656179.f1 (2 * k) = 4 := by
    intro k
    have hland : Nat.land 1 (2 * k) = 0 := by
      rw [hland1]
      omega
    simp only [A047204.P17319659418470656179.f1, SequenceMachineLib.memo_apply, hland]
    norm_num
  have hf_odd : ∀ k, A047204.P17319659418470656179.f1 (2 * k + 1) = 1 := by
    intro k
    have hland : Nat.land 1 (2 * k + 1) = 1 := by
      rw [hland1]
      omega
    simp only [A047204.P17319659418470656179.f1, SequenceMachineLib.memo_apply, hland]
    norm_num
  have hB0 : A047204.P10850442423767892952.a 0 = 3 := by
    unfold A047204.P10850442423767892952.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hBsucc : ∀ m, A047204.P10850442423767892952.a (m + 1)
      = 5 * (m : ℤ) + 7 - A047204.P10850442423767892952.a m := by
    intro m
    unfold A047204.P10850442423767892952.a
    rw [SequenceMachineLib.rec_of_le _ _ (show (1 : ℕ) ≤ m + 1 by omega)]
    simp <;> push_cast <;> ring
  have hB1 : A047204.P10850442423767892952.a 1 = 4 := by
    have h := hBsucc 0
    rw [hB0] at h
    simpa using h
  have hLsucc : ∀ m, A047204.P17319659418470656179.a (m + 1)
      = A047204.P17319659418470656179.a m + A047204.P17319659418470656179.f1 (m + 1) := by
    intro m
    simp only [A047204.P17319659418470656179.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    ring
  have hL0 : A047204.P17319659418470656179.a 0 = 3 := by
    have hf0 : A047204.P17319659418470656179.f1 0 = 4 := by
      simpa using hf_even 0
    simp only [A047204.P17319659418470656179.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0]
    norm_num
  have hLpair : ∀ k, A047204.P17319659418470656179.a (2 * k) = 5 * (k : ℤ) + 3
      ∧ A047204.P17319659418470656179.a (2 * k + 1) = 5 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hL0
      · have h1 := hLsucc 0
        have hf1 : A047204.P17319659418470656179.f1 1 = 1 := by
          simpa using hf_odd 0
        rw [hL0, hf1] at h1
        simpa using h1
    | succ k ih =>
      have heven : A047204.P17319659418470656179.a (2 * (k + 1))
          = 5 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e, hLsucc, ih.2]
        have hf : A047204.P17319659418470656179.f1 ((2 * k + 1) + 1) = 4 := by
          have e2 : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
          rw [e2]
          exact hf_even (k + 1)
        rw [hf]
        push_cast
        ring
      have hodd : A047204.P17319659418470656179.a (2 * (k + 1) + 1)
          = 5 * ((k + 1 : ℕ) : ℤ) + 4 := by
        rw [hLsucc, heven, hf_odd (k + 1)]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hBpair : ∀ k, A047204.P10850442423767892952.a (2 * k) = 5 * (k : ℤ) + 3
      ∧ A047204.P10850442423767892952.a (2 * k + 1) = 5 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · simpa using hB1
    | succ k ih =>
      have heven : A047204.P10850442423767892952.a (2 * (k + 1))
          = 5 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e, hBsucc, ih.2]
        push_cast
        ring
      have hodd : A047204.P10850442423767892952.a (2 * (k + 1) + 1)
          = 5 * ((k + 1 : ℕ) : ℤ) + 4 := by
        rw [hBsucc, heven]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hR : A047204 (n + 1) = A047204.P10850442423767892952.a n := by
    simp [A047204]
  rw [hR]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    rw [hn, (hLpair k).1, (hBpair k).1]
  · rw [hk, (hLpair k).2, (hBpair k).2]
