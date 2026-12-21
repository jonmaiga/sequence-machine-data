import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018154: Powers of fifth root of 14 rounded to nearest integer. -/
theorem A018154.anchor (n : ℕ) :
    A018154 n = round (((14 : ℝ) ^ ((1 : ℝ) / 5)) ^ n) := by
  simp only [A018154, A018154.P12656226651126346357.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
