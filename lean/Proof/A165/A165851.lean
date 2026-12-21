import Prog.A165.A1658
import Proof.A001.A001222

/-- A165851: Totally multiplicative sequence with a(p) = 30: c ^ Ω(n) for c = 30. -/
theorem A165851.anchor (n : ℕ) :
    A165851 (n + 1) = (30 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165851 A165851.P17796726547911974971.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009974 A009974.P5634852946113571447.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
