import Prog.A165.A1658
import Proof.A001.A001222

/-- A165833: Totally multiplicative sequence with a(p) = 12: c ^ Ω(n) for c = 12. -/
theorem A165833.anchor (n : ℕ) :
    A165833 (n + 1) = (12 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165833 A165833.P17010064591193293004.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001021 A001021.P13459149055597848017.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
