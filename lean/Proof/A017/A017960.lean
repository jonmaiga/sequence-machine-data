import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017960: Powers of sqrt(18) rounded up. -/
theorem A017960.anchor (n : ℕ) :
    A017960 n = ⌈√(18 : ℝ) ^ n⌉ := by
  simp only [A017960, A017960.P17529597812179164494.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
