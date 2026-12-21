import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017950: Powers of sqrt(15) rounded to nearest integer. -/
theorem A017950.anchor (n : ℕ) :
    A017950 n = round (√(15 : ℝ) ^ n) := by
  simp only [A017950, A017950.P15998525358839181329.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
