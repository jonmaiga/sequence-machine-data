import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018043: Powers of cube root of 23 rounded to nearest integer. -/
theorem A018043.anchor (n : ℕ) :
    A018043 n = round (((23 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A018043, A018043.P7123361039262672170.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
