import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018064: Powers of fourth root of 7 rounded to nearest integer. -/
theorem A018064.anchor (n : ℕ) :
    A018064 n = round (((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018064, A018064.P4767528338658594735.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
