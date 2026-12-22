import Prog.A165.A1658
import Proof.A001.A001222

/-- A165858: Totally multiplicative sequence with a(p) = 37: c ^ Ω(n) for c = 37. -/
theorem A165858.anchor (n : ℕ) :
    A165858 (n + 1) = (37 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165858 A165858.P3718234211881732985.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009981 A009981.P4016187551899995932.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
