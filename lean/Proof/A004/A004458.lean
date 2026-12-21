import Prog.A004.A0044

/-- A004458: Nimsum n + 17: the bitwise xor of n and 17. -/
theorem A004458.anchor (n : ℕ) :
    A004458 n = ((n ^^^ 17 : ℕ) : ℤ) := by
  unfold A004458 A004458.P13122105448155442734.a
  rw [SequenceMachineLib.memo_apply, Nat.xor_comm]
  rfl
