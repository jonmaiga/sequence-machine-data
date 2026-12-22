import Prog.A165.A1658
import Proof.A001.A001222

/-- A165825: Totally multiplicative sequence with a(p) = 4: c ^ Ω(n) for c = 4. -/
theorem A165825.anchor (n : ℕ) :
    A165825 (n + 1) = (4 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165825 A165825.P13849165785140245908.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A000302 A000302.P5166485833484575275.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
