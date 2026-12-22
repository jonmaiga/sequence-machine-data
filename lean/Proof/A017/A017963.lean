import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017963: Powers of sqrt(19) rounded up. -/
theorem A017963.anchor (n : ℕ) :
    A017963 n = ⌈√(19 : ℝ) ^ n⌉ := by
  simp only [A017963, A017963.P8816144771398755226.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
