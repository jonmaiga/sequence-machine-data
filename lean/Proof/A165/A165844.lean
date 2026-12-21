import Prog.A165.A1658
import Proof.A001.A001222

/-- A165844: Totally multiplicative sequence with a(p) = 23: c ^ Ω(n) for c = 23. -/
theorem A165844.anchor (n : ℕ) :
    A165844 (n + 1) = (23 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165844 A165844.P2909997289907765342.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009967 A009967.P16923268497434393121.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
