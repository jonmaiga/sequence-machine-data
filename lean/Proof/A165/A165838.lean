import Prog.A165.A1658
import Proof.A001.A001222

/-- A165838: Totally multiplicative sequence with a(p) = 17: c ^ Ω(n) for c = 17. -/
theorem A165838.anchor (n : ℕ) :
    A165838 (n + 1) = (17 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165838 A165838.P5083133961345176841.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001026 A001026.P13069715525042150975.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
