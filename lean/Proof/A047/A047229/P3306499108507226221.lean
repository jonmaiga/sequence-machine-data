import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-∑[and(1, C(n, 2))]` -/
theorem A047229.P3306499108507226221.correct : A047229.P3306499108507226221.Spec := by
  intro n
  have hf : ∀ j, P3306499108507226221.f1 j = Nat.land 1 (Nat.choose j 2) := by
    intro j
    simp [P3306499108507226221.f1]
  have hland : ∀ x : ℕ, Nat.land 1 x = x % 2 := by
    intro x
    simp
  have ha : ∀ j, P3306499108507226221.a j =
      (2 * (j : ℤ)) - ((∑ k ∈ Finset.range (j + 1), P3306499108507226221.f1 k : ℕ) : ℤ) := by
    intro j
    simp [P3306499108507226221.a]
  have hperiod : ∀ m, P3306499108507226221.f1 (m + 4) = P3306499108507226221.f1 m := by
    intro m
    have hC : Nat.choose (m + 4) 2 = Nat.choose m 2 + (4 * m + 6) := by
      cases m with
      | zero => decide
      | succ k =>
        rw [Nat.choose_two_right, Nat.choose_two_right]
        have e1 : k + 1 + 4 - 1 = k + 4 := by omega
        have e2 : k + 1 - 1 = k := by omega
        rw [e1, e2]
        have hnum : (k + 1 + 4) * (k + 4) = (k + 1) * k + 2 * (4 * (k + 1) + 6) := by ring
        rw [hnum]
        omega
    rw [hf (m + 4), hf m, hC]
    simp only [hland]
    omega
  have hrecL : ∀ m, P3306499108507226221.a (m + 5) =
      P3306499108507226221.a (m + 4) + P3306499108507226221.a (m + 1) -
        P3306499108507226221.a m := by
    intro m
    have hS5 : (∑ j ∈ Finset.range (m + 5 + 1), P3306499108507226221.f1 j) =
        (∑ j ∈ Finset.range (m + 4 + 1), P3306499108507226221.f1 j) +
          P3306499108507226221.f1 (m + 5) :=
      Finset.sum_range_succ _ _
    have hS1 : (∑ j ∈ Finset.range (m + 1 + 1), P3306499108507226221.f1 j) =
        (∑ j ∈ Finset.range (m + 1), P3306499108507226221.f1 j) +
          P3306499108507226221.f1 (m + 1) :=
      Finset.sum_range_succ _ _
    have hper : P3306499108507226221.f1 (m + 5) = P3306499108507226221.f1 (m + 1) :=
      hperiod (m + 1)
    rw [ha (m + 5), ha (m + 4), ha (m + 1), ha m, hS5, hS1]
    push_cast
    have hperZ : ((P3306499108507226221.f1 (m + 5) : ℕ) : ℤ) =
        ((P3306499108507226221.f1 (m + 1) : ℕ) : ℤ) := by rw [hper]
    rw [hperZ]
    ring
  have hBrec : ∀ m, A047229.P14164567933214653390.a (m + 5) =
      A047229.P14164567933214653390.a (m + 4) +
        A047229.P14164567933214653390.a (m + 1) -
        A047229.P14164567933214653390.a m := by
    intro m
    have hlen : ([0, 2, 3, 4, 6] : List ℤ).length ≤ m + 5 := by
      have hlen5 : ([0, 2, 3, 4, 6] : List ℤ).length = 5 := rfl
      omega
    have hstep := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
    simp only [A047229.P14164567933214653390.a]
    rw [hstep]
    simp [show m + 5 - 1 = m + 4 by omega, show m + 5 - 4 = m + 1 by omega,
      show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega,
      show m + 1 < m + 5 by omega, show m < m + 5 by omega]
  have hA : ∀ k, A047229 (k + 1) = A047229.P14164567933214653390.a k := by
    intro k
    simp [A047229]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> norm_num [ha, hf, hland, Finset.sum_range_succ, A047229,
        A047229.P14164567933214653390.a, SequenceMachineLib.rec_of_lt] <;> decide
    · have hn5 : 5 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have ih4 := ih (m + 4) (by omega)
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [hA (m + 5), hBrec m, hrecL m, ← hA (m + 4), ← hA (m + 1), ← hA m,
        ← ih4, ← ih1, ← ih0]
