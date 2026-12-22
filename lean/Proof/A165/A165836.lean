import Prog.A165.A1658
import Proof.A001.A001222

/-- A165836: Totally multiplicative sequence with a(p) = 15: c ^ Ω(n) for c = 15. -/
theorem A165836.anchor (n : ℕ) :
    A165836 (n + 1) = (15 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165836 A165836.P14095013792876283322.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001024 A001024.P4674574780989564658.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
