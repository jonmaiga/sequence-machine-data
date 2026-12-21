import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018067: Powers of fourth root of 8 rounded to nearest integer. -/
theorem A018067.anchor (n : ℕ) :
    A018067 n = round (((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018067, A018067.P17008007606671554914.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
