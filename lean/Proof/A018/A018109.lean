import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018109: Powers of fourth root of 22 rounded to nearest integer. -/
theorem A018109.anchor (n : ℕ) :
    A018109 n = round (((22 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018109, A018109.P7011005625315940237.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
