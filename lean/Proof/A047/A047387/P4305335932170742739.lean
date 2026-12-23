import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*floor(2*n/3)+n+1` -/
theorem A047387.P4305335932170742739.correct : A047387.P4305335932170742739.Spec := by
  intro n
  have key : ∀ m : ℕ, A047387.P11567559832869142688.a m = 2 * ⌊2 * ((m : ℚ) / 3)⌋ + (m + 1 : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> norm_num [A047387.P11567559832869142688.a, SequenceMachineLib.rec_of_lt] <;> decide
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
        have shift : ∀ q : ℚ, ⌊q + 2⌋ = ⌊q⌋ + 2 := by
          intro q
          rw [Int.floor_eq_iff]
          refine ⟨?_, ?_⟩
          · push_cast
            have h := Int.floor_le q
            linarith
          · push_cast
            have h := Int.lt_floor_add_one q
            linarith
        have ih3 := ih (k + 3) (by omega)
        have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        have hrec : A047387.P11567559832869142688.a (k + 4) = A047387.P11567559832869142688.a (k + 3) + A047387.P11567559832869142688.a (k + 1) - A047387.P11567559832869142688.a k := by
          simp only [A047387.P11567559832869142688.a]
          rw [SequenceMachineLib.rec_of_le ([1, 2, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by show 4 ≤ k + 4; omega)]
          simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega]
          rw [if_pos (show k + 3 < k + 4 by omega), if_pos (show k + 1 < k + 4 by omega), if_pos (show k < k + 4 by omega)]
        have hFa : ⌊2 * (((k + 3 : ℕ) : ℚ) / 3)⌋ = ⌊2 * (((k : ℕ) : ℚ) / 3)⌋ + 2 := by
          have e : 2 * (((k + 3 : ℕ) : ℚ) / 3) = 2 * (((k : ℕ) : ℚ) / 3) + 2 := by push_cast; ring
          rw [e, shift]
        have hFb : ⌊2 * (((k + 4 : ℕ) : ℚ) / 3)⌋ = ⌊2 * (((k + 1 : ℕ) : ℚ) / 3)⌋ + 2 := by
          have e : 2 * (((k + 4 : ℕ) : ℚ) / 3) = 2 * (((k + 1 : ℕ) : ℚ) / 3) + 2 := by push_cast; ring
          rw [e, shift]
        rw [hrec, ih3, ih1, ih0, hFa, hFb]
        push_cast
        ring
  simp [P4305335932170742739.a, A047387, key n]
