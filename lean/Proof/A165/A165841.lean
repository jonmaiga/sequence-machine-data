import Prog.A165.A1658
import Proof.A001.A001222

/-- A165841: Totally multiplicative sequence with a(p) = 20: c ^ Ω(n) for c = 20. -/
theorem A165841.anchor (n : ℕ) :
    A165841 (n + 1) = (20 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165841 A165841.P14052452319099915515.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009964 A009964.P4172866360070751422.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
