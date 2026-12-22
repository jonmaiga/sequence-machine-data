import Prog.A165.A1658
import Proof.A001.A001222

/-- A165847: Totally multiplicative sequence with a(p) = 26: c ^ Ω(n) for c = 26. -/
theorem A165847.anchor (n : ℕ) :
    A165847 (n + 1) = (26 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165847 A165847.P4089340418137391067.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009970 A009970.P5416579341696706587.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
