import Prog.A165.A1658
import Proof.A001.A001222

/-- A165849: Totally multiplicative sequence with a(p) = 28: c ^ Ω(n) for c = 28. -/
theorem A165849.anchor (n : ℕ) :
    A165849 (n + 1) = (28 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165849 A165849.P17595593499798088489.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009972 A009972.P16289466509633370848.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
