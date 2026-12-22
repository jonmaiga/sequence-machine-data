import Prog.A165.A1658
import Proof.A001.A001222

/-- A165829: Totally multiplicative sequence with a(p) = 8: c ^ Ω(n) for c = 8. -/
theorem A165829.anchor (n : ℕ) :
    A165829 (n + 1) = (8 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165829 A165829.P9254517341196850222.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001018 A001018.P5588564631493008987.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
