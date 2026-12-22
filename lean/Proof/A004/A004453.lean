import Prog.A004.A0044

/-- A004453: Nimsum n + 12: the bitwise xor of n and 12. -/
theorem A004453.anchor (n : ℕ) :
    A004453 n = ((n ^^^ 12 : ℕ) : ℤ) := by
  unfold A004453 A004453.P17981870500129272563.a
  rw [SequenceMachineLib.memo_apply]
  rfl
