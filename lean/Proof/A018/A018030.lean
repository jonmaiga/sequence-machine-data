import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018030: Powers of cube root of 19 rounded down. -/
theorem A018030.anchor (n : ℕ) :
    A018030 n = ⌊((19 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018030, A018030.P4560821027132420570.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
