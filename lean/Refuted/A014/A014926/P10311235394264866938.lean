-- n = 210
import Prog.A014.A0149
import Mathlib.Tactic

open SequenceMachineLib

/-- A014926 has the recurrence a(n) = n*11^(n-1) + a(n-1). The program has the factor `(n+1) % 211`, which is 0 at 210
instead of 211. -/
theorem A014926.P10311235394264866938.incorrect : ¬ A014926.P10311235394264866938.Spec := by
  intro h
  have h1 := h 210
  have h0 := h 209
  have r : A014926 (210 + 1) = 211 * 11 ^ 210 + A014926 (209 + 1) := by
    simp only [A014926, A014926.P15030114954730718189.a, Nat.add_sub_cancel]
    rw [rec_of_le _ _ (by simp)]
    norm_num
  rw [← h1, ← h0] at r
  exact absurd r (by decide +kernel)
