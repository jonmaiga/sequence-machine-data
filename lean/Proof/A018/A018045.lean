import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018045: Powers of cube root of 24 rounded down. -/
theorem A018045.anchor (n : ℕ) :
    A018045 n = ⌊((24 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018045, A018045.P11791116757497946798.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
