import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018024: Powers of cube root of 17 rounded down. -/
theorem A018024.anchor (n : ℕ) :
    A018024 n = ⌊((17 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018024, A018024.P14954635159169993979.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
