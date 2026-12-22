import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017969: Powers of sqrt(21) rounded up. -/
theorem A017969.anchor (n : ℕ) :
    A017969 n = ⌈√(21 : ℝ) ^ n⌉ := by
  simp only [A017969, A017969.P7362430290746515714.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
