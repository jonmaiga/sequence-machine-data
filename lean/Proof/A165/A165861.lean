import Prog.A165.A1658
import Proof.A001.A001222

/-- A165861: Totally multiplicative sequence with a(p) = 40: c ^ Ω(n) for c = 40. -/
theorem A165861.anchor (n : ℕ) :
    A165861 (n + 1) = (40 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165861 A165861.P1496784283148483735.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009984 A009984.P10166428479331118956.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
