import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018016: Powers of cube root of 14 rounded to nearest integer. -/
theorem A018016.anchor (n : ℕ) :
    A018016 n = round (((14 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A018016, A018016.P16812204082695019236.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
