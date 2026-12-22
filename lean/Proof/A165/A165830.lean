import Prog.A165.A1658
import Proof.A001.A001222

/-- A165830: Totally multiplicative sequence with a(p) = 9: c ^ Ω(n) for c = 9. -/
theorem A165830.anchor (n : ℕ) :
    A165830 (n + 1) = (9 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165830 A165830.P8080473799805907904.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A001019 A001019.P4632907595368420400.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
