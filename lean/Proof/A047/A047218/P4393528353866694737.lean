import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(2*n*cosh(log(2)))` -/
theorem A047218.P4393528353866694737.correct : A047218.P4393528353866694737.Spec := by
  intro n
  have hcosh : Real.cosh (Real.log (2 : ℝ)) = 5 / 4 := by
    rw [Real.cosh_eq, Real.exp_log (show (0 : ℝ) < 2 by norm_num), Real.exp_neg, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    norm_num
  have hnn : (0 : ℝ) ≤ (2 * (n : ℝ)) * Real.cosh (Real.log (2 : ℝ)) := by
    rw [hcosh]
    positivity
  have hround : SequenceMachineLib.roundAway ((2 * (n : ℝ)) * Real.cosh (Real.log (2 : ℝ))) = ⌊(2 * (n : ℝ)) * Real.cosh (Real.log (2 : ℝ)) + 1 / 2⌋ := by
    unfold SequenceMachineLib.roundAway
    rw [if_pos hnn]
  simp only [P4393528353866694737.a, A047218, A047218.P12362791311827323868.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hround, hcosh]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hL : ⌊2 * (((k + k : ℕ) : ℝ)) * (5 / 4) + 1 / 2⌋ = 5 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hR : ⌊(5 * (((k + k : ℕ) : ℚ) + 1)) / 2⌋ = 5 * (k : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hL, hR]
    ring
  · have hL : ⌊2 * (((2 * k + 1 : ℕ) : ℝ)) * (5 / 4) + 1 / 2⌋ = 5 * (k : ℤ) + 3 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hR : ⌊(5 * (((2 * k + 1 : ℕ) : ℚ) + 1)) / 2⌋ = 5 * (k : ℤ) + 5 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hL, hR]
    ring
