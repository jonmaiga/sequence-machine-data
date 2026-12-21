import Prog.A004.A0044

/-- A004463: Nimsum n + 22: the bitwise xor of n and 22. -/
theorem A004463.anchor (n : ℕ) :
    A004463 n = ((n ^^^ 22 : ℕ) : ℤ) := by
  unfold A004463 A004463.P4983739786013873500.a
  rw [SequenceMachineLib.memo_apply]
  rfl
