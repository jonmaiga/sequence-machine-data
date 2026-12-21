import Prog.A004.A0044

/-- A004449: Nimsum n + 8: the bitwise xor of n and 8. -/
theorem A004449.anchor (n : ℕ) :
    A004449 n = ((n ^^^ 8 : ℕ) : ℤ) := by
  unfold A004449 A004449.P313340910208716549.a
  rw [SequenceMachineLib.memo_apply]
  rfl
