import Prog.A165.A1658
import Proof.A001.A001222

/-- A165845: Totally multiplicative sequence with a(p) = 24: c ^ Ω(n) for c = 24. -/
theorem A165845.anchor (n : ℕ) :
    A165845 (n + 1) = (24 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165845 A165845.P16982408470161344518.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009968 A009968.P13303915653291488908.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
