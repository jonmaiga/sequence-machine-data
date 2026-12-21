import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018127: Powers of fifth root of 5 rounded to nearest integer. -/
theorem A018127.anchor (n : ℕ) :
    A018127 n = round (((5 : ℝ) ^ ((1 : ℝ) / 5)) ^ n) := by
  simp only [A018127, A018127.P4168323977292389068.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
