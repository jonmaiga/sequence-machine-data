import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `4*n-and(n, -2)` -/
theorem A047233.P4795668466931344669.correct : A047233.P4795668466931344669.Spec := by
  have hld : ∀ k : ℕ, k.ldiff 1 = 2 * (k / 2) := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
        have h1 : Nat.testBit 1 0 = true := by decide
        have h2 : Nat.testBit (2 * (k / 2)) 0 = false := by
          simp [Nat.testBit]
        rw [Nat.testBit_ldiff, h1, h2]
        simp
    | succ i =>
        have hpos : 0 < 2 ^ i := pow_pos (by norm_num) i
        have hlt : (1 : ℕ) < 2 * 2 ^ i := by omega
        have h1 : Nat.testBit 1 (i + 1) = false := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', Nat.div_eq_of_lt hlt]
        have h2 : Nat.testBit (2 * (k / 2)) (i + 1) = Nat.testBit k (i + 1) := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', Nat.div_div_eq_div_mul,
            Nat.mul_div_mul_left]
        rw [Nat.testBit_ldiff, h1, h2]
        simp
  have hland : ∀ k : ℕ, Int.land (k : ℤ) (-2) = ((2 * (k / 2) : ℕ) : ℤ) := by
    intro k
    have e : Int.land (k : ℤ) (-2) = ((k.ldiff 1 : ℕ) : ℤ) := rfl
    rw [e, hld k]
  have hb0 : A047233.P16963656262737619274.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by simp)
    exact h
  have hb : ∀ m : ℕ, A047233.P16963656262737619274.a (m + 1) =
      6 * (((m : ℤ) + 1) + 1) - A047233.P16963656262737619274.a m - 8 := by
    intro m
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := m + 1) (by simp)
    show SequenceMachineLib.rec [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (m + 1) =
      6 * (((m : ℤ) + 1) + 1) - SequenceMachineLib.rec [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) m - 8
    simpa using h
  have key : ∀ n : ℕ, 4 * (n : ℤ) - Int.land (n : ℤ) (-2) =
      A047233.P16963656262737619274.a n := by
    intro n
    induction n with
    | zero =>
        rw [hb0, hland 0]
        simp
    | succ n ih =>
        show 4 * (((n + 1 : ℕ) : ℤ)) - Int.land (((n + 1 : ℕ) : ℤ)) (-2) =
          A047233.P16963656262737619274.a (n + 1)
        have hsum : Int.land (((n + 1 : ℕ) : ℤ)) (-2) + Int.land (n : ℤ) (-2) = 2 * (n : ℤ) := by
          rw [hland (n + 1), hland n]
          omega
        rw [hb n]
        omega
  intro n
  exact key n
