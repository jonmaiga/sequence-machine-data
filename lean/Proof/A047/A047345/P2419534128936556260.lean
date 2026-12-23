import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7-round(-a(n-2))` with `a(0)=0, a(1)=4` -/
theorem A047345.P2419534128936556260.correct : A047345.P2419534128936556260.Spec := by
  intro n
  have ha_step : ∀ k, 2 ≤ k →
      P2419534128936556260.a k = 7 - (-P2419534128936556260.a (k - 2)) := by
    intro k hk
    have hlt : k - 2 < k := by omega
    unfold P2419534128936556260.a
    rw [SequenceMachineLib.rec_of_le ([0, 4] : List ℤ) _ hk]
    simp [hlt]
  have hb_step : ∀ k, 2 ≤ k →
      A047345 (k + 1) = A047345 (k - 2 + 1) + 7 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have heq : (7 * ((m + 2 : ℕ) : ℚ)) / 2 = (7 * (m : ℚ)) / 2 + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    unfold A047345 P6949138983340683766.a
    simp only [SequenceMachineLib.memo_apply]
    rw [show m + 2 + 1 - 1 = m + 2 by omega,
      show m + 2 - 2 + 1 - 1 = m by omega, heq]
    simp
  have key : ∀ k, P2419534128936556260.a k = A047345 (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · interval_cases k <;>
          norm_num [P2419534128936556260.a, A047345,
            P6949138983340683766.a, SequenceMachineLib.rec_of_lt]
      · have hk2 : 2 ≤ k := by omega
        have hlt : k - 2 < k := by omega
        rw [ha_step k hk2, hb_step k hk2, ih (k - 2) hlt]
        ring
  exact key n
