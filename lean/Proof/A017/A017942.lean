import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017942: Powers of sqrt(12) rounded up. -/
theorem A017942.anchor (n : ℕ) :
    A017942 n = ⌈√(12 : ℝ) ^ n⌉ := by
  simp only [A017942, A017942.P3996894579897601799.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
