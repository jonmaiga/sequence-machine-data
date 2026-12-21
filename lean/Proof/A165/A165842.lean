import Prog.A165.A1658
import Proof.A001.A001222

/-- A165842: Totally multiplicative sequence with a(p) = 21: c ^ Ω(n) for c = 21. -/
theorem A165842.anchor (n : ℕ) :
    A165842 (n + 1) = (21 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165842 A165842.P5032537310093836169.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009965 A009965.P13848697580637964592.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
