import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017913: Powers of sqrt(3) rounded down. -/
theorem A017913.anchor (n : ℕ) :
    A017913 n = ⌊√(3 : ℝ) ^ n⌋ := by
  simp only [A017913, A017913.P9232263445672830313.a, SequenceMachineLib.memo_apply]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
