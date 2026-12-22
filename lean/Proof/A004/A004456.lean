import Prog.A004.A0044

/-- A004456: Nimsum n + 15: the bitwise xor of n and 15. -/
theorem A004456.anchor (n : ℕ) :
    A004456 n = ((n ^^^ 15 : ℕ) : ℤ) := by
  unfold A004456 A004456.P11933863548073512996.a
  rw [SequenceMachineLib.memo_apply, Nat.xor_comm]
  rfl
