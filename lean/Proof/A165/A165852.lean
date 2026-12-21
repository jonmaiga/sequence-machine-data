import Prog.A165.A1658
import Proof.A001.A001222

/-- A165852: Totally multiplicative sequence with a(p) = 31: c ^ Ω(n) for c = 31. -/
theorem A165852.anchor (n : ℕ) :
    A165852 (n + 1) = (31 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165852 A165852.P18213510886168504377.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009975 A009975.P17022346385264887538.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
