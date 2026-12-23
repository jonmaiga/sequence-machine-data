import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(lcm(5, 5*n)/2)` -/
theorem A047218.P4308474720869452247.correct : A047218.P4308474720869452247.Spec := by
  intro n
  have hlcm : Nat.lcm 5 (5 * n) = 5 * n := by
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (dvd_mul_right 5 n) (dvd_refl _)
    · exact Nat.dvd_lcm_right 5 (5 * n)
  have hx : (0 : ℚ) ≤ ((5 * n : ℕ) : ℚ) / 2 := by positivity
  have hLHS : P4308474720869452247.a n = ⌊((5 * n : ℕ) : ℚ) / 2 + 1 / 2⌋ := by
    simp only [P4308474720869452247.a, SequenceMachineLib.memo_apply, hlcm]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hx]
  have hRHS : A047218 (n + 1) = ⌊(5 * ((n : ℚ) + 1)) / 2⌋ - 2 := by
    simp only [A047218, A047218.P12362791311827323868.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hLHS, hRHS]
  have hfloor : ⌊(5 * ((n : ℚ) + 1)) / 2⌋ =
      ⌊((5 * n : ℕ) : ℚ) / 2 + 1 / 2⌋ + 2 := by
    rw [Int.floor_eq_iff]
    have hle := Int.floor_le (((5 * n : ℕ) : ℚ) / 2 + 1 / 2)
    have hlt := Int.lt_floor_add_one (((5 * n : ℕ) : ℚ) / 2 + 1 / 2)
    push_cast at hle hlt ⊢
    constructor <;> linarith
  rw [hfloor]
  omega
