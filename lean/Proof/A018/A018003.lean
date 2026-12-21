import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018003: Powers of cube root of 10 rounded down. -/
theorem A018003.anchor (n : ℕ) :
    A018003 n = ⌊((10 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018003, A018003.P8392069369485400393.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
