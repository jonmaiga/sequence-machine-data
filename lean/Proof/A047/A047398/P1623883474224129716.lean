import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2*gcd(2, n)+1]-2` -/
theorem A047398.P1623883474224129716.correct : A047398.P1623883474224129716.Spec := by
  have hR : ∀ m : ℕ, A047398 (m + 1) = ((4 * (m + 1) + (m + 1) % 2 : ℕ) : ℤ) - 2 := by
    intro m
    simp [A047398, A047398.P3880250006736175098.a]
  intro n
  induction n with
  | zero =>
    rw [hR 0]
    simp [P1623883474224129716.a, P1623883474224129716.f1]
  | succ k ih =>
    have hL : P1623883474224129716.a (k + 1) =
        P1623883474224129716.a k + ((P1623883474224129716.f1 (k + 1) : ℕ) : ℤ) := by
      simp only [P1623883474224129716.a, SequenceMachineLib.memo_apply]
      rw [Finset.sum_range_succ]
      push_cast
      ring
    rw [hR (k + 1), hL, ih, hR k]
    by_cases hpar : (k + 1) % 2 = 0
    · have hmod2 : ((k + 1) + 1) % 2 = 1 := by omega
      have hfval : P1623883474224129716.f1 (k + 1) = 5 := by
        simp only [P1623883474224129716.f1, SequenceMachineLib.memo_apply]
        rw [Nat.gcd_rec, hpar]
        simp
      rw [hfval, hpar, hmod2]
      push_cast
      ring
    · have hmod1 : (k + 1) % 2 = 1 := by omega
      have hmod2 : ((k + 1) + 1) % 2 = 0 := by omega
      have hfval : P1623883474224129716.f1 (k + 1) = 3 := by
        simp only [P1623883474224129716.f1, SequenceMachineLib.memo_apply]
        rw [Nat.gcd_rec, hmod1]
        simp
      rw [hfval, hmod1, hmod2]
      push_cast
      ring
