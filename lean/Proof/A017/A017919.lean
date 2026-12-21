import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017919: Powers of sqrt(5) rounded down. -/
theorem A017919.anchor (n : ℕ) :
    A017919 n = ⌊√(5 : ℝ) ^ n⌋ := by
  simp only [A017919, A017919.P3552188439400927295.a, SequenceMachineLib.memo_apply]
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
