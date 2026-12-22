import Prog.A165.A1658
import Proof.A001.A001222

/-- A165835: Totally multiplicative sequence with a(p) = 14: c ^ Ω(n) for c = 14. -/
theorem A165835.anchor (n : ℕ) :
    A165835 (n + 1) = (14 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165835 A165835.P17203836253839306619.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001023 A001023.P6038982845282737124.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
