import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017935: Powers of sqrt(10) rounded to nearest integer. -/
theorem A017935.anchor (n : ℕ) :
    A017935 n = round (√(10 : ℝ) ^ n) := by
  simp only [A017935, A017935.P14683990616673394281.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
