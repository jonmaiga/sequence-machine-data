import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017945: Powers of sqrt(13) rounded up. -/
theorem A017945.anchor (n : ℕ) :
    A017945 n = ⌈√(13 : ℝ) ^ n⌉ := by
  simp only [A017945, A017945.P1346838137632415498.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
