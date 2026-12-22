import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018006: Powers of cube root of 11 rounded down. -/
theorem A018006.anchor (n : ℕ) :
    A018006 n = ⌊((11 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018006, A018006.P12550283863343103991.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
