import Prog.A165.A1658
import Proof.A001.A001222

/-- A165843: Totally multiplicative sequence with a(p) = 22: c ^ Ω(n) for c = 22. -/
theorem A165843.anchor (n : ℕ) :
    A165843 (n + 1) = (22 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165843 A165843.P5763867915767332634.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009966 A009966.P9226435468646209523.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
