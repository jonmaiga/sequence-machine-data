import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018010: Powers of cube root of 12 rounded to nearest integer. -/
theorem A018010.anchor (n : ℕ) :
    A018010 n = round (((12 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A018010, A018010.P3177161722198752500.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
