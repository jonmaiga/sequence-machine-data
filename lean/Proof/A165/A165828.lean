import Prog.A165.A1658
import Proof.A001.A001222

/-- A165828: Totally multiplicative sequence with a(p) = 7: c ^ Ω(n) for c = 7. -/
theorem A165828.anchor (n : ℕ) :
    A165828 (n + 1) = (7 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165828 A165828.P4152720861513737696.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A000420 A000420.P3695589171832359676.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
