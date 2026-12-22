import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018097: Powers of fourth root of 18 rounded to nearest integer. -/
theorem A018097.anchor (n : ℕ) :
    A018097 n = round (((18 : ℝ) ^ ((1 : ℝ) / 4)) ^ n) := by
  simp only [A018097, A018097.P8047196703899382887.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
