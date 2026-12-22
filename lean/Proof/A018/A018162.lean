import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018162: Powers of fifth root of 17 rounded down. -/
theorem A018162.anchor (n : ℕ) :
    A018162 n = ⌊((17 : ℝ) ^ ((1 : ℝ) / 5)) ^ n⌋ := by
  simp only [A018162, A018162.P18189621660395438062.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
