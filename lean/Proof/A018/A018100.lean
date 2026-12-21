import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018100: Powers of fourth root of 19 rounded to nearest integer. -/
theorem A018100.anchor (n : ℕ) :
    A018100 n = round (((19 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018100, A018100.P1167688119497041151.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
