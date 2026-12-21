import Prog.A004.A0044

/-- A004452: Nimsum n + 11: the bitwise xor of n and 11. -/
theorem A004452.anchor (n : ℕ) :
    A004452 n = ((n ^^^ 11 : ℕ) : ℤ) := by
  unfold A004452 A004452.P9652803155959929146.a
  rw [SequenceMachineLib.memo_apply]
  rfl
