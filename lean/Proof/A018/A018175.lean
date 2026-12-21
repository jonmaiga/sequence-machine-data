import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018175: Powers of fifth root of 21 rounded to nearest integer. -/
theorem A018175.anchor (n : ℕ) :
    A018175 n = round (((21 : ℝ) ^ ((1 : ℝ) / 5)) ^ n) := by
  simp only [A018175, A018175.P7538646468649582105.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
