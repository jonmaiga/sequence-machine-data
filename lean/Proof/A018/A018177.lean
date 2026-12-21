import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018177: Powers of fifth root of 22 rounded down. -/
theorem A018177.anchor (n : ℕ) :
    A018177 n = ⌊((22 : ℝ) ^ ((1 : ℝ) / 5)) ^ n⌋ := by
  simp only [A018177, A018177.P5745912587314525532.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
