import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017924: Powers of sqrt(6) rounded up. -/
theorem A017924.anchor (n : ℕ) :
    A017924 n = ⌈√(6 : ℝ) ^ n⌉ := by
  simp only [A017924, A017924.P11130058852722133170.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
