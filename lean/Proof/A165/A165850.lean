import Prog.A165.A1658
import Proof.A001.A001222

/-- A165850: Totally multiplicative sequence with a(p) = 29: c ^ Ω(n) for c = 29. -/
theorem A165850.anchor (n : ℕ) :
    A165850 (n + 1) = (29 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165850 A165850.P3497399414355724484.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009973 A009973.P5838128863185223012.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
