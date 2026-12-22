import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017964: Powers of sqrt(20) rounded down. -/
theorem A017964.anchor (n : ℕ) :
    A017964 n = ⌊√(20 : ℝ) ^ n⌋ := by
  simp only [A017964, A017964.P8214688072289645585.a, SequenceMachineLib.memo_apply]
  rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
