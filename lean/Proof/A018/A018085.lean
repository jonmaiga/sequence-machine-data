import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018085: Powers of fourth root of 14 rounded to nearest integer. -/
theorem A018085.anchor (n : ℕ) :
    A018085 n = round (((14 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018085, A018085.P14192843371343894989.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
