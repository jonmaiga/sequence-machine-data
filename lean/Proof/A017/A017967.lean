import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017967: Powers of sqrt(21) rounded down. -/
theorem A017967.anchor (n : ℕ) :
    A017967 n = ⌊√(21 : ℝ) ^ n⌋ := by
  simp only [A017967, A017967.P17121751743321943625.a, SequenceMachineLib.memo_apply]
  rw [show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
