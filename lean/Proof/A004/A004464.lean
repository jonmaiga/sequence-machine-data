import Prog.A004.A0044

/-- A004464: Nimsum n + 23: the bitwise xor of n and 23. -/
theorem A004464.anchor (n : ℕ) :
    A004464 n = ((n ^^^ 23 : ℕ) : ℤ) := by
  unfold A004464 A004464.P11103565470095839840.a
  rw [SequenceMachineLib.memo_apply, Nat.xor_comm]
  rfl
