import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*and(1, n)+3*n` -/
theorem A047264.P7317358496500204872.correct : A047264.P7317358496500204872.Spec := by
  intro n
  have hland : ∀ k : ℕ, Nat.land 1 k = k % 2 := by
    intro k
    simp
  have hB0 : A047264.P12676331808566527065.a 0 = 0 := by
    simp only [A047264.P12676331808566527065.a]
    rw [SequenceMachineLib.rec_of_lt [(0 : ℤ)] _ (show 0 < [(0 : ℤ)].length by decide)]
    simp
  induction n with
  | zero =>
      simp [P7317358496500204872.a, A047264, hB0]
  | succ n ih =>
      show (P7317358496500204872.a (n + 1) : ℤ) = A047264 (n + 1 + 1)
      have hB : A047264.P12676331808566527065.a (n + 1)
          = 6 * ((n : ℤ) + 1 + 1) - A047264.P12676331808566527065.a n - 7 := by
        simp only [A047264.P12676331808566527065.a]
        rw [SequenceMachineLib.rec_of_le [(0 : ℤ)] _ (Nat.le_add_left 1 n)]
        simp
      have ih' : A047264.P12676331808566527065.a n = (P7317358496500204872.a n : ℤ) := by
        simpa only [A047264, Nat.add_sub_cancel] using ih.symm
      simp only [A047264, Nat.add_sub_cancel]
      rw [hB, ih']
      simp only [P7317358496500204872.a, SequenceMachineLib.memo_apply, hland]
      push_cast
      omega
