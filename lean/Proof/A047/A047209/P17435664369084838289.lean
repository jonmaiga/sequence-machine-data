import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[n²]+∑[and(1, n)]` -/
theorem A047209.P17435664369084838289.correct : A047209.P17435664369084838289.Spec := by
  unfold P17435664369084838289.Spec
  have hf2 : ∀ j, P17435664369084838289.f2 j = j % 2 := by
    intro j
    simp [P17435664369084838289.f2, Nat.land_comm]
  have ha_eq : ∀ k, P17435664369084838289.a k =
      ((k : ℤ) + 1) ^ 2 - (k : ℤ) ^ 2 +
        ∑ j ∈ Finset.range (k + 1), (P17435664369084838289.f2 j : ℤ) := by
    intro k
    simp [P17435664369084838289.a, P17435664369084838289.f1]
  have hB : ∀ m, P17435664369084838289.a (m + 2) =
      P17435664369084838289.a m + 5 := by
    intro m
    have hpar : (P17435664369084838289.f2 (m + 1) : ℤ) +
        (P17435664369084838289.f2 (m + 2) : ℤ) = 1 := by
      have hnat : P17435664369084838289.f2 (m + 1) +
          P17435664369084838289.f2 (m + 2) = 1 := by
        rw [hf2, hf2]
        omega
      have hc := congrArg (fun t : ℕ => (t : ℤ)) hnat
      push_cast at hc
      exact hc
    have hsum : (∑ j ∈ Finset.range (m + 2 + 1),
          (P17435664369084838289.f2 j : ℤ)) =
        (∑ j ∈ Finset.range (m + 1), (P17435664369084838289.f2 j : ℤ)) + 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hpar]
    rw [ha_eq (m + 2), ha_eq m, hsum]
    push_cast
    ring
  have hb : ∀ m, P980479515713272986.a (m + 2) =
      P980479515713272986.a m + 5 := by
    intro m
    unfold P980479515713272986.a
    rw [SequenceMachineLib.rec_of_le [1, 4] _
      (by simp only [List.length_cons, List.length_nil]; omega)]
    simp [show m + 2 - 2 = m by omega, show m < m + 2 by omega]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn2 : n < 2
    · interval_cases n <;>
        simp [A047209, P980479515713272986.a, SequenceMachineLib.rec_of_lt,
          ha_eq, P17435664369084838289.f1, hf2, Finset.sum_range_succ]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have ih_m := ih m (by omega)
      have hA : A047209 (m + 2 + 1) = A047209 (m + 1) + 5 := by
        unfold A047209
        simp only [show m + 2 + 1 - 1 = m + 2 by omega,
          show m + 1 - 1 = m by omega]
        rw [hb m]
        push_cast
        ring
      rw [hB m, ih_m, hA]
