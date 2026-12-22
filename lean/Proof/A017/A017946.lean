import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017946: Powers of sqrt(14) rounded down. -/
theorem A017946.anchor (n : ℕ) :
    A017946 n = ⌊√(14 : ℝ) ^ n⌋ := by
  simp only [A017946, A017946.P6063358024097126326.a, SequenceMachineLib.memo_apply]
  rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
