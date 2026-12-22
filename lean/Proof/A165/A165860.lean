import Prog.A165.A1658
import Proof.A001.A001222

/-- A165860: Totally multiplicative sequence with a(p) = 39: c ^ Ω(n) for c = 39. -/
theorem A165860.anchor (n : ℕ) :
    A165860 (n + 1) = (39 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165860 A165860.P7953139741850917803.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009983 A009983.P15808763319762972401.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
