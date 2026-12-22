import Prog.A165.A1658
import Proof.A001.A001222

/-- A165867: Totally multiplicative sequence with a(p) = 46: c ^ Ω(n) for c = 46. -/
theorem A165867.anchor (n : ℕ) :
    A165867 (n + 1) = (46 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165867 A165867.P18347111077468795038.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009990 A009990.P16574812573373832758.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
