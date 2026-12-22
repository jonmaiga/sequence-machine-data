import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017948: Powers of sqrt(14) rounded up. -/
theorem A017948.anchor (n : ℕ) :
    A017948 n = ⌈√(14 : ℝ) ^ n⌉ := by
  simp only [A017948, A017948.P14549424571590619429.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
