-- n = 81
import Prog.A014.A0149
import Mathlib.Tactic

open SequenceMachineLib

/-- A014901 has the recurrence a(n) = 18*a(n-1) + n. The program sums powers of 18 with the exponent `n % 81`, so its
term at 81 is 18^0 instead of 18^81, and the recurrence fails there. -/
theorem A014901.P2312305861063033172.incorrect : ¬ A014901.P2312305861063033172.Spec := by
  intro h
  have h1 := h 81
  have h0 := h 80
  have r : A014901 (81 + 1) = 18 * A014901 (80 + 1) + 82 := by
    simp only [A014901, A014901.P9583659100584473357.a, Nat.add_sub_cancel]
    rw [rec_of_le _ _ (by simp)]
    norm_num
  rw [← h1, ← h0] at r
  exact absurd r (by decide +kernel)
