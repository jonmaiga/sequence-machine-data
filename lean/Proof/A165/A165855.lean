import Prog.A165.A1658
import Proof.A001.A001222

/-- A165855: Totally multiplicative sequence with a(p) = 34: c ^ Ω(n) for c = 34. -/
theorem A165855.anchor (n : ℕ) :
    A165855 (n + 1) = (34 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165855 A165855.P13066396038362190654.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009978 A009978.P8746595508513741110.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
