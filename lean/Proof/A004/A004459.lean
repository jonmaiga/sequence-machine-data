import Prog.A004.A0044

/-- A004459: Nimsum n + 18: the bitwise xor of n and 18. -/
theorem A004459.anchor (n : ℕ) :
    A004459 n = ((n ^^^ 18 : ℕ) : ℤ) := by
  unfold A004459 A004459.P6315174008285999898.a
  rw [SequenceMachineLib.memo_apply, Nat.xor_comm]
  rfl
