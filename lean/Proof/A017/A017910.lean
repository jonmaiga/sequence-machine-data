import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017910: Powers of sqrt(2) rounded down. -/
theorem A017910.anchor (n : ℕ) :
    A017910 n = ⌊√(2 : ℝ) ^ n⌋ := by
  simp only [A017910, A017910.P15542471758442603211.a, SequenceMachineLib.memo_apply]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
