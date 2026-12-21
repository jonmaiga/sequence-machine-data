import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018028: Powers of cube root of 18 rounded to nearest integer. -/
theorem A018028.anchor (n : ℕ) :
    A018028 n = round (((18 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A018028, A018028.P5830603224487268178.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
