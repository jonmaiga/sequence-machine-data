import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017973: Powers of sqrt(23) rounded down. -/
theorem A017973.anchor (n : ℕ) :
    A017973 n = ⌊√(23 : ℝ) ^ n⌋ := by
  simp only [A017973, A017973.P5626673355597780268.a, SequenceMachineLib.memo_apply]
  rw [show (23 : ℝ) = ((23 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
