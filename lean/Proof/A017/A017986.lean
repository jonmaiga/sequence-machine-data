import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017986: Powers of cube root of 4 rounded to nearest integer. -/
theorem A017986.anchor (n : ℕ) :
    A017986 n = round (((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A017986, A017986.P4285738452838893498.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
