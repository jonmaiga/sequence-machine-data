import Prog.A165.A1658
import Proof.A001.A001222

/-- A165834: Totally multiplicative sequence with a(p) = 13: c ^ Ω(n) for c = 13. -/
theorem A165834.anchor (n : ℕ) :
    A165834 (n + 1) = (13 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165834 A165834.P2792776688975445478.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001022 A001022.P3547963708719749738.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
