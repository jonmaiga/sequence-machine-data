import Prog.A165.A1658
import Proof.A001.A001222

/-- A165837: Totally multiplicative sequence with a(p) = 16: c ^ Ω(n) for c = 16. -/
theorem A165837.anchor (n : ℕ) :
    A165837 (n + 1) = (16 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165837 A165837.P14027273194055988795.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001025 A001025.P3316013991110943976.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
