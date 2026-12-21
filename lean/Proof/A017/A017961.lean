import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017961: Powers of sqrt(19) rounded down. -/
theorem A017961.anchor (n : ℕ) :
    A017961 n = ⌊√(19 : ℝ) ^ n⌋ := by
  simp only [A017961, A017961.P10892891714077674605.a, SequenceMachineLib.memo_apply]
  rw [show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
