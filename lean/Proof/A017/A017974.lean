import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017974: Powers of sqrt(23) rounded to nearest integer. -/
theorem A017974.anchor (n : ℕ) :
    A017974 n = round (√(23 : ℝ) ^ n) := by
  simp only [A017974, A017974.P17644686889605105599.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
