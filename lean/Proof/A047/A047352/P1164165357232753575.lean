import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(7/3*floor(3*n/2))` -/
theorem A047352.P1164165357232753575.correct : A047352.P1164165357232753575.Spec := by
  intro n
  have h_even : ∀ k : ℕ, P1164165357232753575.a (2 * k) = 7 * (k : ℤ) := by
    intro k
    have hi : ⌊(3 * ((2 * k : ℕ) : ℚ)) / 2⌋ = 3 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P1164165357232753575.a, SequenceMachineLib.memo_apply]
    rw [hi, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have h_odd : ∀ k : ℕ, P1164165357232753575.a (2 * k + 1) = 7 * (k : ℤ) + 2 := by
    intro k
    have hi : ⌊(3 * ((2 * k + 1 : ℕ) : ℚ)) / 2⌋ = 3 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P1164165357232753575.a, SequenceMachineLib.memo_apply]
    rw [hi, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hrec : ∀ m : ℕ, 1 ≤ m →
      P16406665835080388334.a m =
        7 * ((m : ℤ) + 1) - P16406665835080388334.a (m - 1) - 12 := by
    intro m hm
    have hlt : m - 1 < m := by omega
    simp only [P16406665835080388334.a]
    rw [SequenceMachineLib.rec_of_le [0]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 12) hm]
    simp [hlt]
  have h0 : P16406665835080388334.a 0 = 0 := by
    simp only [P16406665835080388334.a]
    rw [SequenceMachineLib.rec_of_lt [0]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 12) (by simp)]
    simp
  have key : ∀ m : ℕ, P1164165357232753575.a m = P16406665835080388334.a m := by
    intro m
    induction m with
    | zero =>
      show P1164165357232753575.a 0 = P16406665835080388334.a 0
      rw [h0]
      simpa using h_even 0
    | succ m ih =>
      show P1164165357232753575.a (m + 1) = P16406665835080388334.a (m + 1)
      have hB := hrec (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hB
      rw [hB, ← ih]
      obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, m = 2 * k ∨ m = 2 * k + 1 :=
        ⟨m / 2, by omega⟩
      · subst hk
        rw [h_even k, h_odd k]
        push_cast
        ring
      · subst hk
        have harg : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
        rw [harg, h_even (k + 1), h_odd k]
        push_cast
        ring
  have hfinal : A047352 (n + 1) = P16406665835080388334.a n := by
    simp [A047352]
  rw [hfinal]
  exact key n
