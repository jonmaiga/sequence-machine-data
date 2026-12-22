import Prog.A004.A0044

/-- A004465: Nimsum n + 24: the bitwise xor of n and 24. -/
theorem A004465.anchor (n : ℕ) :
    A004465 n = ((n ^^^ 24 : ℕ) : ℤ) := by
  unfold A004465 A004465.P16475507626578770177.a
  rw [SequenceMachineLib.memo_apply, Nat.xor_comm]
  rfl
