import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018004: Powers of cube root of 10 rounded to nearest integer. -/
theorem A018004.anchor (n : ℕ) :
    A018004 n = round (((10 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A018004, A018004.P16559126696998755901.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
