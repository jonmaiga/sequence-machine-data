import Prog.A165.A1658
import Proof.A001.A001222

/-- A165865: Totally multiplicative sequence with a(p) = 44: c ^ Ω(n) for c = 44. -/
theorem A165865.anchor (n : ℕ) :
    A165865 (n + 1) = (44 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165865 A165865.P17000396365909108431.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009988 A009988.P646334392193707381.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
