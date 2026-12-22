import Prog.A165.A1658
import Proof.A001.A001222

/-- A165869: Totally multiplicative sequence with a(p) = 48: c ^ Ω(n) for c = 48. -/
theorem A165869.anchor (n : ℕ) :
    A165869 (n + 1) = (48 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165869 A165869.P11993690607599438549.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009992 A009992.P1841841845672871444.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
