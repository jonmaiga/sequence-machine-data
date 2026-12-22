import Prog.A165.A1658
import Proof.A001.A001222

/-- A165831: Totally multiplicative sequence with a(p) = 10: c ^ Ω(n) for c = 10. -/
theorem A165831.anchor (n : ℕ) :
    A165831 (n + 1) = (10 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165831 A165831.P18296274249843642018.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A011557 A011557.P11220211478167790856.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
