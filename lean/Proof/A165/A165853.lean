import Prog.A165.A1658
import Proof.A001.A001222

/-- A165853: Totally multiplicative sequence with a(p) = 32: c ^ Ω(n) for c = 32. -/
theorem A165853.anchor (n : ℕ) :
    A165853 (n + 1) = (32 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165853 A165853.P10925487056640305467.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009976 A009976.P429902976959801054.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
