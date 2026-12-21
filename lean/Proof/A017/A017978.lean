import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017978: Powers of sqrt(24) rounded up. -/
theorem A017978.anchor (n : ℕ) :
    A017978 n = ⌈√(24 : ℝ) ^ n⌉ := by
  simp only [A017978, A017978.P7810504544621147641.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
