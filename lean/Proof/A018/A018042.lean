import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018042: Powers of cube root of 23 rounded down. -/
theorem A018042.anchor (n : ℕ) :
    A018042 n = ⌊((23 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018042, A018042.P3459466618623817975.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
