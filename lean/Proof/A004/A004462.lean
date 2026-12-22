import Prog.A004.A0044

/-- A004462: Nimsum n + 21: the bitwise xor of n and 21. -/
theorem A004462.anchor (n : ℕ) :
    A004462 n = ((n ^^^ 21 : ℕ) : ℤ) := by
  unfold A004462 A004462.P8309459996160460028.a
  rw [SequenceMachineLib.memo_apply, Nat.xor_comm]
  rfl
