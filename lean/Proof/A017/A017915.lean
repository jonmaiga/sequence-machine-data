import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017915: Powers of sqrt(3) rounded up. -/
theorem A017915.anchor (n : ℕ) :
    A017915 n = ⌈√(3 : ℝ) ^ n⌉ := by
  simp only [A017915, A017915.P6110732589952207282.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl
