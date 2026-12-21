import Prog.A165.A1658
import Proof.A001.A001222

/-- A165832: Totally multiplicative sequence with a(p) = 11: c ^ Ω(n) for c = 11. -/
theorem A165832.anchor (n : ℕ) :
    A165832 (n + 1) = (11 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165832 A165832.P6428681695269553368.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001020 A001020.P6110418391945528251.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
