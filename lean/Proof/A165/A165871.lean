import Prog.A165.A1658
import Proof.A001.A001222

/-- A165871: Totally multiplicative sequence with a(p) = 50: c ^ Ω(n) for c = 50. -/
theorem A165871.anchor (n : ℕ) :
    A165871 (n + 1) = (50 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165871 A165871.P13269622015636055377.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A165800 A165800.P17590532597499004222.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
