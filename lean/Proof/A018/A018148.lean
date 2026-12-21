import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018148: Powers of fifth root of 12 rounded to nearest integer. -/
theorem A018148.anchor (n : ℕ) :
    A018148 n = round (((12 : ℝ) ^ ((1 : ℝ) / 5)) ^ n) := by
  simp only [A018148, A018148.P14232182123024688494.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
