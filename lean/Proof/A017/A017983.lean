import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017983: Powers of cube root of 3 rounded to nearest integer. -/
theorem A017983.anchor (n : ℕ) :
    A017983 n = round (((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A017983, A017983.P1771809161547523124.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
