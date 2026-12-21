import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018019: Powers of cube root of 15 rounded to nearest integer. -/
theorem A018019.anchor (n : ℕ) :
    A018019 n = round (((15 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A018019, A018019.P8371660953020754817.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
