import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018073: Powers of fourth root of 10 rounded to nearest integer. -/
theorem A018073.anchor (n : ℕ) :
    A018073 n = round (((10 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018073, A018073.P12688293634514484333.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
