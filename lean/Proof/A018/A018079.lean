import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018079: Powers of fourth root of 12 rounded to nearest integer. -/
theorem A018079.anchor (n : ℕ) :
    A018079 n = round (((12 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018079, A018079.P14753023873512482232.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
