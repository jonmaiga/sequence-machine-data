import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(lcm(2, 2*n+1)-n/2)` -/
theorem A047385.P7710160123256752546.correct : A047385.P7710160123256752546.Spec := by
  intro n
  simp only [P7710160123256752546.a, A047385, P5979542889575210673.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hgcd : Nat.gcd 2 (2 * n + 1) = 1 := by
    rw [Nat.gcd_rec, hmod, Nat.gcd_one_left]
  have hlcm : Nat.lcm 2 (2 * n + 1) = 4 * n + 2 := by
    have h := Nat.gcd_mul_lcm 2 (2 * n + 1)
    rw [hgcd, one_mul] at h
    rw [h]
    ring
  have hle := Int.floor_le (((n : ℚ) + 1) / 2)
  have hlt := Int.lt_floor_add_one (((n : ℚ) + 1) / 2)
  have h3 : (n : ℤ) - 1 < 2 * ⌊((n : ℚ) + 1) / 2⌋ := by
    have h4 : (((n : ℤ) - 1 : ℤ) : ℚ) < ((2 * ⌊((n : ℚ) + 1) / 2⌋ : ℤ) : ℚ) := by
      push_cast
      linarith [hlt]
    exact_mod_cast h4
  have hge : (n : ℚ) / 2 ≤ (⌊((n : ℚ) + 1) / 2⌋ : ℚ) := by
    have h5 : (n : ℤ) ≤ 2 * ⌊((n : ℚ) + 1) / 2⌋ := by omega
    have h6 : ((n : ℤ) : ℚ) ≤ ((2 * ⌊((n : ℚ) + 1) / 2⌋ : ℤ) : ℚ) := by
      exact_mod_cast h5
    push_cast at h6
    linarith
  have key : ⌊((4 * n + 2 : ℕ) : ℚ) - (n : ℚ) / 2⌋
      = 4 * (n : ℤ) + 2 - ⌊((n : ℚ) + 1) / 2⌋ := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith [hge, hle, hlt]
  rw [hlcm, key]
  push_cast
  ring
