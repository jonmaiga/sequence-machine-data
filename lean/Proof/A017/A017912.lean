import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017912: Powers of sqrt(2) rounded up. -/
theorem A017912.anchor (n : ℕ) :
    A017912 n = ⌈√(2 : ℝ) ^ n⌉ := by
  simp only [A017912, A017912.P5863680861404256064.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
