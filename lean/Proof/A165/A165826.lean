import Prog.A165.A1658
import Proof.A001.A001222

/-- A165826: Totally multiplicative sequence with a(p) = 5: c ^ Ω(n) for c = 5. -/
theorem A165826.anchor (n : ℕ) :
    A165826 (n + 1) = (5 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165826 A165826.P17731145702728149685.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A000351 A000351.P3157381177678935815.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
