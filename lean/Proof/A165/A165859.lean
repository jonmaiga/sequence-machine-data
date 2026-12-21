import Prog.A165.A1658
import Proof.A001.A001222

/-- A165859: Totally multiplicative sequence with a(p) = 38: c ^ Ω(n) for c = 38. -/
theorem A165859.anchor (n : ℕ) :
    A165859 (n + 1) = (38 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165859 A165859.P13366309492400885190.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009982 A009982.P7291663588826199634.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
