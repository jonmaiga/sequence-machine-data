import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017992: Powers of cube root of 6 rounded to nearest integer. -/
theorem A017992.anchor (n : ℕ) :
    A017992 n = round (((6 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A017992, A017992.P7080197699977789945.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
