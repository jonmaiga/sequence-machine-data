import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018115: Powers of fourth root of 24 rounded to nearest integer. -/
theorem A018115.anchor (n : ℕ) :
    A018115 n = round (((24 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018115, A018115.P2915647392709698732.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
