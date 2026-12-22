import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017951: Powers of sqrt(15) rounded up. -/
theorem A017951.anchor (n : ℕ) :
    A017951 n = ⌈√(15 : ℝ) ^ n⌉ := by
  simp only [A017951, A017951.P4743721663244329506.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
