import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018076: Powers of fourth root of 11 rounded to nearest integer. -/
theorem A018076.anchor (n : ℕ) :
    A018076 n = round (((11 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018076, A018076.P10992735860476291149.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
