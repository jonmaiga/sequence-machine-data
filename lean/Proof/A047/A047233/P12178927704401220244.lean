import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, 3*n+1)-1` -/
theorem A047233.P12178927704401220244.correct : A047233.P12178927704401220244.Spec := by
  intro n
  have hlor0 : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  have hlor1 : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k + 1)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1]
        simp
  have hB0 : P16963656262737619274.a 0 = 0 := by
    show SequenceMachineLib.rec [0] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _ (by exact Nat.zero_lt_one)]
    simp
  have hBstep : ∀ m : ℕ, P16963656262737619274.a (m + 1) = 6 * ((m : ℤ) + 1 + 1) - P16963656262737619274.a m - 8 := by
    intro m
    show SequenceMachineLib.rec [0] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (m + 1) = 6 * ((m : ℤ) + 1 + 1) - SequenceMachineLib.rec [0] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) m - 8
    rw [SequenceMachineLib.rec_of_le _ _ (by exact Nat.succ_le_succ (Nat.zero_le m))]
    simp
  have hmain : ∀ n : ℕ, P16963656262737619274.a n = (Nat.lor 1 (3 * n + 1) : ℤ) - 1 := by
    intro n
    induction n with
    | zero =>
        rw [hB0]
        have hz : Nat.lor 1 (3 * 0 + 1) = 1 := by
          have h := hlor1 0
          simpa using h
        rw [hz]
        norm_num
    | succ m ih =>
        rw [hBstep m, ih]
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have e1 : 3 * (k + k) + 1 = 2 * (3 * k) + 1 := by ring
          have e2 : 3 * (k + k + 1) + 1 = 2 * (3 * k + 2) := by ring
          rw [e1, e2, hlor1, hlor0]
          push_cast
          ring
        · have e1 : 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) := by ring
          have e2 : 3 * (2 * k + 1 + 1) + 1 = 2 * (3 * k + 3) + 1 := by ring
          rw [e1, e2, hlor0, hlor1]
          push_cast
          ring
  show (Nat.lor 1 (3 * n + 1) : ℤ) - 1 = P16963656262737619274.a n
  exact (hmain n).symm
