import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[5-2*and(1, n)]-2` -/
theorem A047398.P6288025304139435943.correct : A047398.P6288025304139435943.Spec := by
  intro n
  have hA : ∀ m : ℕ, A047398 (m + 1)
      = 4 * ((m : ℤ) + 1) + (((m + 1) % 2 : ℕ) : ℤ) - 2 := by
    intro m
    simp only [A047398, A047398.P3880250006736175098.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    push_cast
    ring
  rw [hA n]
  induction n with
  | zero =>
    norm_num [P6288025304139435943.a, P6288025304139435943.f1]
  | succ k ih =>
    have ha : P6288025304139435943.a (k + 1)
        = P6288025304139435943.a k + (5 - (2 * Nat.land 1 (k + 1) : ℤ)) := by
      simp only [P6288025304139435943.a, P6288025304139435943.f1,
        SequenceMachineLib.memo_apply, Finset.sum_range_succ]
      ring
    have hland : Nat.land 1 (k + 1) = (k + 1) % 2 := by
      first
      | omega
      | simp
    rw [ha, ih, hland]
    push_cast
    omega
