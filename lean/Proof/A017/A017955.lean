import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017955: Powers of sqrt(17) rounded down. -/
theorem A017955.anchor (n : ℕ) :
    A017955 n = ⌊√(17 : ℝ) ^ n⌋ := by
  simp only [A017955, A017955.P9984987457799614466.a, SequenceMachineLib.memo_apply]
  rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl
