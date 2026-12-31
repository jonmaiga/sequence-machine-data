-- n = 255
import Prog.A135.A1355
import Mathlib.Tactic

open SequenceMachineLib

/-- A135518 has the recurrence a(n) = 15*a(n-1) + 1. The program sums powers of 15 with the exponent `n % 255`, so it
adds 1 instead of 15^255 at 255, and the recurrence fails there. -/
theorem A135518.P3161025240125405127.incorrect : ¬ A135518.P3161025240125405127.Spec := by
  intro h
  have h1 := h 255
  have h0 := h 254
  have r : A135518 (255 + 1) = 15 * A135518 (254 + 1) + 1 := by
    simp only [A135518, A135518.P2132915257929064057.a, Nat.add_sub_cancel]
    rw [rec_of_le _ _ (by simp)]
    norm_num
  rw [← h1, ← h0] at r
  exact absurd r (by decide +kernel)
