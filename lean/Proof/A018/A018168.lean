import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018168: Powers of fifth root of 19 rounded down. -/
theorem A018168.anchor (n : ℕ) :
    A018168 n = ⌊((19 : ℝ) ^ ((1 : ℝ) / 5)) ^ n⌋ := by
  simp only [A018168, A018168.P1486902536757321213.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
