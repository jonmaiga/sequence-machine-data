import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017938: Powers of sqrt(11) rounded to nearest integer. -/
theorem A017938.anchor (n : ℕ) :
    A017938 n = round (√(11 : ℝ) ^ n) := by
  simp only [A017938, A017938.P5449101172350679803.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
