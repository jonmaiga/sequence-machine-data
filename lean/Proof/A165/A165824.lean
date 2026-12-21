import Prog.A165.A1658
import Proof.A001.A001222

/-- A165824: Totally multiplicative sequence with a(p) = 3: c ^ Ω(n) for c = 3. -/
theorem A165824.anchor (n : ℕ) :
    A165824 (n + 1) = (3 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165824 A165824.P4759849129403630457.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A000244 A000244.P17162167222172810417.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
