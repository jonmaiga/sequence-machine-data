import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018106: Powers of fourth root of 21 rounded to nearest integer. -/
theorem A018106.anchor (n : ℕ) :
    A018106 n = round (((21 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018106, A018106.P4013518639670967208.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
