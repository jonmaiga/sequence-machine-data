import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018132: Powers of fifth root of 7 rounded down. -/
theorem A018132.anchor (n : ℕ) :
    A018132 n = ⌊((7 : ℝ) ^ ((1 : ℝ) / 5)) ^ n⌋ := by
  simp only [A018132, A018132.P14846082595715997503.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
