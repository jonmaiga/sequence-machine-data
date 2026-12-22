import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018088: Powers of fourth root of 15 rounded to nearest integer. -/
theorem A018088.anchor (n : ℕ) :
    A018088 n = round (((15 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018088, A018088.P18234037345618883268.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
