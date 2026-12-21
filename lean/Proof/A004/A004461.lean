import Prog.A004.A0044

/-- A004461: Nimsum n + 20: the bitwise xor of n and 20. -/
theorem A004461.anchor (n : ℕ) :
    A004461 n = ((n ^^^ 20 : ℕ) : ℤ) := by
  unfold A004461 A004461.P6677947374748279948.a
  rw [SequenceMachineLib.memo_apply, Nat.xor_comm]
  rfl
