import Prog.A165.A1658
import Proof.A001.A001222

/-- A165854: Totally multiplicative sequence with a(p) = 33: c ^ Ω(n) for c = 33. -/
theorem A165854.anchor (n : ℕ) :
    A165854 (n + 1) = (33 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165854 A165854.P7914514876152478852.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009977 A009977.P6044351241941811310.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
