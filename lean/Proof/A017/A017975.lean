import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017975: Powers of sqrt(23) rounded up. -/
theorem A017975.anchor (n : ℕ) :
    A017975 n = ⌈√(23 : ℝ) ^ n⌉ := by
  simp only [A017975, A017975.P14785410818165074267.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
