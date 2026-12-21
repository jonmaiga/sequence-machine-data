import Prog.A165.A1658
import Proof.A001.A001222

/-- A165857: Totally multiplicative sequence with a(p) = 36: c ^ Ω(n) for c = 36. -/
theorem A165857.anchor (n : ℕ) :
    A165857 (n + 1) = (36 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165857 A165857.P17164663293495663433.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009980 A009980.P2226722169121836870.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
