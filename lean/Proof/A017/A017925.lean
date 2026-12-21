import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017925: Powers of sqrt(7) rounded down. -/
theorem A017925.anchor (n : ℕ) :
    A017925 n = ⌊√(7 : ℝ) ^ n⌋ := by
  simp only [A017925, A017925.P5362820570440638091.a, SequenceMachineLib.memo_apply]
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
