import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018061: Powers of fourth root of 6 rounded to nearest integer. -/
theorem A018061.anchor (n : ℕ) :
    A018061 n = round (((6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018061, A018061.P6372660784948082056.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
