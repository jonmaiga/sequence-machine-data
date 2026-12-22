import Prog.A165.A1658
import Proof.A001.A001222

/-- A165856: Totally multiplicative sequence with a(p) = 35: c ^ Ω(n) for c = 35. -/
theorem A165856.anchor (n : ℕ) :
    A165856 (n + 1) = (35 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165856 A165856.P5802177516445775874.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009979 A009979.P6645447862625895551.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
