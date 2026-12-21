import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017922: Powers of sqrt(6) rounded down. -/
theorem A017922.anchor (n : ℕ) :
    A017922 n = ⌊√(6 : ℝ) ^ n⌋ := by
  simp only [A017922, A017922.P3143830636783746622.a, SequenceMachineLib.memo_apply]
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
