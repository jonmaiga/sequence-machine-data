import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017957: Powers of sqrt(17) rounded up. -/
theorem A017957.anchor (n : ℕ) :
    A017957 n = ⌈√(17 : ℝ) ^ n⌉ := by
  simp only [A017957, A017957.P5148408155058597547.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
