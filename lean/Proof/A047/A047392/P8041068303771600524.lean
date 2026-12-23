import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(lcm(7*n, n)/4)` -/
theorem A047392.P8041068303771600524.correct : A047392.P8041068303771600524.Spec := by
  intro n
  have hlcm : Nat.lcm (7 * n) n = 7 * n := by
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (dvd_refl _) ⟨7, by ring⟩
    · exact Nat.dvd_lcm_left _ _
  have ha : P8041068303771600524.a n = ⌊(Nat.lcm (7 * n) n : ℚ) / 4⌋ := rfl
  have hA : A047392 (n + 1) = (n : ℤ) + ⌊(3 * n : ℚ) / 4⌋ := rfl
  rw [ha, hA, hlcm]
  have harg : (((7 * n : ℕ) : ℚ) / 4) = (3 * n : ℚ) / 4 + ((n : ℤ) : ℚ) := by
    push_cast
    ring
  rw [harg, Int.floor_add_intCast]
  omega
