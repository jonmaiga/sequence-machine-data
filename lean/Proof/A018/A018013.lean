import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018013: Powers of cube root of 13 rounded to nearest integer. -/
theorem A018013.anchor (n : ℕ) :
    A018013 n = round (((13 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A018013, A018013.P10968953885026456035.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
