import Prog.A004.A0044

/-- A004450: Nimsum n + 9: the bitwise xor of n and 9. -/
theorem A004450.anchor (n : ℕ) :
    A004450 n = ((n ^^^ 9 : ℕ) : ℤ) := by
  unfold A004450 A004450.P1899869037817167883.a
  rw [SequenceMachineLib.memo_apply]
  rfl
