import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017940: Powers of sqrt(12) rounded down. -/
theorem A017940.anchor (n : ℕ) :
    A017940 n = ⌊√(12 : ℝ) ^ n⌋ := by
  simp only [A017940, A017940.P16374725668855636944.a, SequenceMachineLib.memo_apply]
  rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
