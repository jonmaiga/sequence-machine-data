import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*(n+1)-n²%3` -/
theorem A047254.P4142204201284799444.correct : A047254.P4142204201284799444.Spec := by
  intro n
  have key : ∀ k, A047254.P975492896153018350.a k =
      P4142204201284799444.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp only [A047254.P975492896153018350.a, P4142204201284799444.a, SequenceMachineLib.memo_apply] <;> rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> decide
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
        have hper : ∀ x : ℕ, ((x + 3) ^ 2 % 3) = (x ^ 2 % 3) := by
          intro x
          have h : (x + 3) ^ 2 = x ^ 2 + 6 * x + 9 := by ring
          rw [h]
          omega
        have hlen : ([2, 3, 5, 8] : List ℤ).length ≤ m + 4 := by
          have h4 : ([2, 3, 5, 8] : List ℤ).length = 4 := rfl
          omega
        have hrec : A047254.P975492896153018350.a (m + 4) =
            A047254.P975492896153018350.a (m + 3) +
            A047254.P975492896153018350.a (m + 1) -
            A047254.P975492896153018350.a m := by
          simp only [A047254.P975492896153018350.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp [show m + 4 - 1 < m + 4 by omega,
            show m + 4 - 3 < m + 4 by omega,
            show m + 4 - 4 < m + 4 by omega,
            show m + 3 < m + 4 by omega,
            show m + 1 < m + 4 by omega,
            show m < m + 4 by omega]
        rw [hrec, ih (m + 3) (by omega), ih (m + 1) (by omega), ih m (by omega)]
        simp only [P4142204201284799444.a, SequenceMachineLib.memo_apply]
        have e1 : (((m + 3) ^ 2 % 3 : ℕ) : ℤ) = ((m ^ 2 % 3 : ℕ) : ℤ) := by
          rw [hper m]
        have e2 : (((m + 4) ^ 2 % 3 : ℕ) : ℤ) = (((m + 1) ^ 2 % 3 : ℕ) : ℤ) := by
          rw [show m + 4 = (m + 1) + 3 by omega, hper (m + 1)]
        rw [e1, e2]
        push_cast
        ring
  simp only [A047254, Nat.add_sub_cancel]
  exact (key n).symm
