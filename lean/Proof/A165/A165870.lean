import Prog.A165.A1658
import Proof.A001.A001222

/-- A165870: Totally multiplicative sequence with a(p) = 49: c ^ Ω(n) for c = 49. -/
theorem A165870.anchor (n : ℕ) :
    A165870 (n + 1) = (49 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165870 A165870.P12113986638084041405.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A087752 A087752.P9313098847540107125.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
