import Prog.A165.A1658
import Proof.A001.A001222

/-- A165862: Totally multiplicative sequence with a(p) = 41: c ^ Ω(n) for c = 41. -/
theorem A165862.anchor (n : ℕ) :
    A165862 (n + 1) = (41 : ℤ) ^ ArithmeticFunction.cardFactors (n + 1) := by
  unfold A165862 A165862.P4425763062884177657.a
  rw [SequenceMachineLib.memo_apply, Nat.add_sub_cancel, A001222.anchor (n + 1) (by omega), Int.toNat_natCast]
  unfold A009985 A009985.P2418920347418015536.a
  rw [SequenceMachineLib.memo_apply]
  push_cast
  rfl
