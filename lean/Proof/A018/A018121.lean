import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018121: Powers of fifth root of 3 rounded to nearest integer. -/
theorem A018121.anchor (n : ℕ) :
    A018121 n = round (((3 : ℝ) ^ ((1 : ℝ) / 5)) ^ n) := by
  simp only [A018121, A018121.P7947034240546211439.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
