import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018058: Powers of fourth root of 5 rounded to nearest integer. -/
theorem A018058.anchor (n : ℕ) :
    A018058 n = round (((5 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018058, A018058.P5996780747590626093.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
