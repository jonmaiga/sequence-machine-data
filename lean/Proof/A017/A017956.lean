import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017956: Powers of sqrt(17) rounded to nearest integer. -/
theorem A017956.anchor (n : ℕ) :
    A017956 n = round (√(17 : ℝ) ^ n) := by
  simp only [A017956, A017956.P6177832784213659451.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
