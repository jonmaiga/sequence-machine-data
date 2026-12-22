import Prog.A165.A1658
import Proof.A001.A001222

/-- A165839: Totally multiplicative sequence with a(p) = 18: c ^ Ω(n) for c = 18. -/
theorem A165839.anchor (n : ℕ) :
    A165839 (n + 1) = (18 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165839 A165839.P6712792213881481991.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001027 A001027.P8202857041892658342.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
