import Prog.A004.A0044

/-- A004447: Nimsum n + 6: the bitwise xor of n and 6. -/
theorem A004447.anchor (n : ℕ) :
    A004447 n = ((n ^^^ 6 : ℕ) : ℤ) := by
  unfold A004447 A004447.P4564016562929070659.a
  rw [SequenceMachineLib.memo_apply]
  rfl
