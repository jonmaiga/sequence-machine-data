import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017968: Powers of sqrt(21) rounded to nearest integer. -/
theorem A017968.anchor (n : ℕ) :
    A017968 n = round (√(21 : ℝ) ^ n) := by
  simp only [A017968, A017968.P3313262516108285858.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
