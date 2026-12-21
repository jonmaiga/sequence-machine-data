import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018094: Powers of fourth root of 17 rounded to nearest integer. -/
theorem A018094.anchor (n : ℕ) :
    A018094 n = round (((17 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018094, A018094.P7089206949465162185.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
