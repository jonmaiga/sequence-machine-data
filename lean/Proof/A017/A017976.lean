import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017976: Powers of sqrt(24) rounded down. -/
theorem A017976.anchor (n : ℕ) :
    A017976 n = ⌊√(24 : ℝ) ^ n⌋ := by
  simp only [A017976, A017976.P14997319104183218160.a, SequenceMachineLib.memo_apply]
  rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
