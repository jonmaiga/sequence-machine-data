import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017939: Powers of sqrt(11) rounded up. -/
theorem A017939.anchor (n : ℕ) :
    A017939 n = ⌈√(11 : ℝ) ^ n⌉ := by
  simp only [A017939, A017939.P1779623224888557858.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
