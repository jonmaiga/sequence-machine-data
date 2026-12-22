import Prog.A004.A0044

/-- A004454: Nimsum n + 13: the bitwise xor of n and 13. -/
theorem A004454.anchor (n : ℕ) :
    A004454 n = ((n ^^^ 13 : ℕ) : ℤ) := by
  unfold A004454 A004454.P13525141591151696075.a
  rw [SequenceMachineLib.memo_apply, Nat.xor_comm]
  rfl
