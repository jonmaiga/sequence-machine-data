import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018157: Powers of fifth root of 15 rounded to nearest integer. -/
theorem A018157.anchor (n : ℕ) :
    A018157 n = round (((15 : ℝ) ^ ((1 : ℝ) / 5)) ^ n) := by
  simp only [A018157, A018157.P1069620189047636789.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
