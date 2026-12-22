import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017965: Powers of sqrt(20) rounded to nearest integer. -/
theorem A017965.anchor (n : ℕ) :
    A017965 n = round (√(20 : ℝ) ^ n) := by
  simp only [A017965, A017965.P577559006634562251.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
