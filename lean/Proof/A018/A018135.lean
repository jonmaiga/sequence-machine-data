import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018135: Powers of fifth root of 8 rounded down. -/
theorem A018135.anchor (n : ℕ) :
    A018135 n = ⌊((8 : ℝ) ^ ((1 : ℝ) / 5)) ^ n⌋ := by
  simp only [A018135, A018135.P5969121266142873838.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
