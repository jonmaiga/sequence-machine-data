import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017995: Powers of cube root of 7 rounded to nearest integer. -/
theorem A017995.anchor (n : ℕ) :
    A017995 n = round (((7 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A017995, A017995.P10481796493008747646.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
