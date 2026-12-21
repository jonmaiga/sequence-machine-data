import Prog.A165.A1658
import Proof.A001.A001222

/-- A165868: Totally multiplicative sequence with a(p) = 47: c ^ Ω(n) for c = 47. -/
theorem A165868.anchor (n : ℕ) :
    A165868 (n + 1) = (47 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165868 A165868.P14978725313786192994.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009991 A009991.P18054387366177757036.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
