import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018082: Powers of fourth root of 13 rounded to nearest integer. -/
theorem A018082.anchor (n : ℕ) :
    A018082 n = round (((13 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018082, A018082.P16674709508726984476.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
