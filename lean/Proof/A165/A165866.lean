import Prog.A165.A1658
import Proof.A001.A001222

/-- A165866: Totally multiplicative sequence with a(p) = 45: c ^ Ω(n) for c = 45. -/
theorem A165866.anchor (n : ℕ) :
    A165866 (n + 1) = (45 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165866 A165866.P14532051783926075687.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009989 A009989.P16892934977051528746.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
