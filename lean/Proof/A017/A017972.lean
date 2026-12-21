import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017972: Powers of sqrt(22) rounded up. -/
theorem A017972.anchor (n : ℕ) :
    A017972 n = ⌈√(22 : ℝ) ^ n⌉ := by
  simp only [A017972, A017972.P17522841527677559939.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
