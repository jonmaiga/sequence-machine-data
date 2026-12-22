import Prog.A165.A1658
import Proof.A001.A001222

/-- A165864: Totally multiplicative sequence with a(p) = 43: c ^ Ω(n) for c = 43. -/
theorem A165864.anchor (n : ℕ) :
    A165864 (n + 1) = (43 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165864 A165864.P18323365507929884974.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009987 A009987.P8841735311481153621.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
