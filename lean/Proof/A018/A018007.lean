import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018007: Powers of cube root of 11 rounded to nearest integer. -/
theorem A018007.anchor (n : ℕ) :
    A018007 n = round (((11 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) := by
  simp only [A018007, A018007.P16703951481824979667.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
