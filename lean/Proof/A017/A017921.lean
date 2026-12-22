import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017921: Powers of sqrt(5) rounded up. -/
theorem A017921.anchor (n : ℕ) :
    A017921 n = ⌈√(5 : ℝ) ^ n⌉ := by
  simp only [A017921, A017921.P12717952701421239029.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
