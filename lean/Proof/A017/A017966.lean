import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017966: Powers of sqrt(20) rounded up. -/
theorem A017966.anchor (n : ℕ) :
    A017966 n = ⌈√(20 : ℝ) ^ n⌉ := by
  simp only [A017966, A017966.P140310431696499413.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
