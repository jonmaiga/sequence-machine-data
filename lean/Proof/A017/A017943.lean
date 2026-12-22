import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017943: Powers of sqrt(13) rounded down. -/
theorem A017943.anchor (n : ℕ) :
    A017943 n = ⌊√(13 : ℝ) ^ n⌋ := by
  simp only [A017943, A017943.P13793515004937900677.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow_rpow (by norm_num)]
  all_goals push_cast
  all_goals rfl
