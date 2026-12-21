import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018027: Powers of cube root of 18 rounded down. -/
theorem A018027.anchor (n : ℕ) :
    A018027 n = ⌊((18 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018027, A018027.P3102652915185541206.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
