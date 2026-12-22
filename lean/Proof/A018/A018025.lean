import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018025: Powers of cube root of 17 rounded to nearest integer. -/
theorem A018025.anchor (n : ℕ) :
    A018025 n = round (((17 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A018025, A018025.P7099176975664744632.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
