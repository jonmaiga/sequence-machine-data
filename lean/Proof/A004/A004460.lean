import Prog.A004.A0044

/-- A004460: Nimsum n + 19: the bitwise xor of n and 19. -/
theorem A004460.anchor (n : ℕ) :
    A004460 n = ((n ^^^ 19 : ℕ) : ℤ) := by
  unfold A004460 A004460.P12866462814468922612.a
  rw [SequenceMachineLib.memo_apply, Nat.xor_comm]
  rfl
