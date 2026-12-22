import Prog.A165.A1658
import Proof.A001.A001222

/-- A165827: Totally multiplicative sequence with a(p) = 6: c ^ Ω(n) for c = 6. -/
theorem A165827.anchor (n : ℕ) :
    A165827 (n + 1) = (6 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165827 A165827.P4021865755216149742.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A000400 A000400.P10889281521385558416.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
