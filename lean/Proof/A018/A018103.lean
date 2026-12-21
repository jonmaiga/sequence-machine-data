import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018103: Powers of fourth root of 20 rounded to nearest integer. -/
theorem A018103.anchor (n : ℕ) :
    A018103 n = round (((20 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018103, A018103.P11939854597086477035.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
