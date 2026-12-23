import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5-round(-a(n-2))` with `a(0)=0, a(1)=2` -/
theorem A047215.P5897193195122425781.correct : A047215.P5897193195122425781.Spec := by
  intro n
  have ha_step : ∀ k, 2 ≤ k → P5897193195122425781.a k = 5 + P5897193195122425781.a (k - 2) := by
    intro k hk
    have hlt : k - 2 < k := by omega
    unfold P5897193195122425781.a
    rw [SequenceMachineLib.rec_of_le ([0, 2] : List ℤ) _ hk]
    simp [hlt]
  have hb_step : ∀ k, 2 ≤ k → A047215 k = A047215 (k - 2) + 5 := by
    intro k hk
    have heq : (5 * (k : ℚ)) / 2 = (5 * (((k - 2 : ℕ) : ℚ))) / 2 + 5 := by
      have h2 : (((k - 2 : ℕ) : ℚ)) = (k : ℚ) - 2 := by
        rw [Nat.cast_sub hk]
        simp
      rw [h2]
      ring
    unfold A047215 P13086733239284223739.a
    simp only [SequenceMachineLib.memo_apply]
    rw [heq, show (5 : ℚ) = ((5 : ℤ) : ℚ) by norm_num, Int.floor_add_intCast]
  have hf0 : A047215 0 = 0 := by
    unfold A047215 P13086733239284223739.a
    simp
  have hf1 : A047215 1 = 2 := by
    unfold A047215 P13086733239284223739.a
    simp only [SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> norm_num
  have key : ∀ k, P5897193195122425781.a k = A047215 k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · interval_cases k <;> simp [P5897193195122425781.a, SequenceMachineLib.rec_of_lt, hf0, hf1]
      · have hk2 : 2 ≤ k := by omega
        have hlt : k - 2 < k := by omega
        rw [ha_step k hk2, hb_step k hk2, ih (k - 2) hlt]
        ring
  exact key n
