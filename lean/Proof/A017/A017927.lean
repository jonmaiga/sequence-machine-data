import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017927: Powers of sqrt(7) rounded up. -/
theorem A017927.anchor (n : ℕ) :
    A017927 n = ⌈√(7 : ℝ) ^ n⌉ := by
  simp only [A017927, A017927.P6728662461545588756.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
