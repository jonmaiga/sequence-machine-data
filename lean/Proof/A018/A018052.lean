import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018052: Powers of fourth root of 3 rounded to nearest integer. -/
theorem A018052.anchor (n : ℕ) :
    A018052 n = round (((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018052, A018052.P5388622727807734156.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
