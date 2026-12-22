import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017944: Powers of sqrt(13) rounded to nearest integer. -/
theorem A017944.anchor (n : ℕ) :
    A017944 n = round (√(13 : ℝ) ^ n) := by
  simp only [A017944, A017944.P1513595564302998042.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
