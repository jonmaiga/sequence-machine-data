import Prog.A165.A1658
import Proof.A001.A001222

/-- A165846: Totally multiplicative sequence with a(p) = 25: c ^ Ω(n) for c = 25. -/
theorem A165846.anchor (n : ℕ) :
    A165846 (n + 1) = (25 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165846 A165846.P15448378011374713456.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009969 A009969.P12267461118234656815.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
