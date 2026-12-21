import Prog.A165.A1658
import Proof.A001.A001222

/-- A165840: Totally multiplicative sequence with a(p) = 19: c ^ Ω(n) for c = 19. -/
theorem A165840.anchor (n : ℕ) :
    A165840 (n + 1) = (19 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165840 A165840.P2237934329416837817.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001029 A001029.P392232542921323933.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
