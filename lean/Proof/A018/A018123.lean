import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018123: Powers of fifth root of 4 rounded down. -/
theorem A018123.anchor (n : ℕ) :
    A018123 n = ⌊((4 : ℝ) ^ ((1 : ℝ) / 5)) ^ n⌋ := by
  simp only [A018123, A018123.P947965484352094533.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
