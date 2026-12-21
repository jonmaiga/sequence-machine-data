import Prog.A165.A1658
import Proof.A001.A001222

/-- A165848: Totally multiplicative sequence with a(p) = 27: c ^ Ω(n) for c = 27. -/
theorem A165848.anchor (n : ℕ) :
    A165848 (n + 1) = (27 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165848 A165848.P15695634691562620467.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009971 A009971.P9460515136028193919.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
