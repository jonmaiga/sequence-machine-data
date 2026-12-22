import Prog.A165.A1658
import Proof.A001.A001222

/-- A165863: Totally multiplicative sequence with a(p) = 42: c ^ Ω(n) for c = 42. -/
theorem A165863.anchor (n : ℕ) :
    A165863 (n + 1) = (42 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165863 A165863.P992363060869858210.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009986 A009986.P706516958195369301.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
