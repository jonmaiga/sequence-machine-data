import Prog.A004.A0044

/-- A004455: Nimsum n + 14: the bitwise xor of n and 14. -/
theorem A004455.anchor (n : ℕ) :
    A004455 n = ((n ^^^ 14 : ℕ) : ℤ) := by
  unfold A004455 A004455.P10627834048321180499.a
  rw [SequenceMachineLib.memo_apply, Nat.xor_comm]
  rfl
