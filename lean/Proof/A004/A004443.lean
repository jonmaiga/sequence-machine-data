import Prog.A004.A0044

/-- A004443: Nimsum n + 2: the bitwise xor of n and 2. -/
theorem A004443.anchor (n : ℕ) :
    A004443 n = ((n ^^^ 2 : ℕ) : ℤ) := by
  unfold A004443 A004443.P9647128915024091745.a
  rw [SequenceMachineLib.memo_apply]
  rfl
