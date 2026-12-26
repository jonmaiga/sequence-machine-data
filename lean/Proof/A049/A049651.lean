import Prog.A049.A0496
import Proof.A000.A000045

open SequenceMachineLib

/-! The canonical program of A049651 is `4*a(n-1)+a(n-2)+2` with `a(0..1) = 0, 1`. -/

local notation "prog" => A049651.P13896596399977477955.a

private theorem prog_step (n : ℕ) : prog (n + 2) = 4 * prog (n + 1) + prog n + 2 := by
  conv_lhs => rw [A049651.P13896596399977477955.a, rec_of_le _ _ (by simp)]
  simp [A049651.P13896596399977477955.a]

private theorem fib_step (n : ℕ) : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
  exact_mod_cast Nat.fib_add_two

private theorem two_mul_prog (n : ℕ) : 2 * (prog n : ℤ) + 1 = A000045 (3 * n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A049651.P13896596399977477955.a, rec_of_lt, A000045.anchor]
  | one => simp [A049651.P13896596399977477955.a, rec_of_lt, A000045.anchor, Nat.fib_add_two]
  | more n h0 h1 =>
    rw [prog_step]
    simp only [A000045.anchor] at *
    have e1 := fib_step (3 * n + 1)
    have e2 := fib_step (3 * n + 2)
    have e3 := fib_step (3 * n + 3)
    have e4 := fib_step (3 * n + 4)
    have e5 := fib_step (3 * n + 5)
    push_cast at *
    ring_nf at *
    linarith

/-- A049651: the name formula, `(F(3*n+1) - 1)/2` with the Fibonacci numbers F. -/
theorem A049651.anchor (n : ℕ) : (A049651 n : ℚ) = ((A000045 (3 * n + 1) : ℚ) - 1) / 2 := by
  have h : (2 : ℚ) * (prog n : ℚ) + 1 = A000045 (3 * n + 1) := by exact_mod_cast two_mul_prog n
  simp only [A049651]
  push_cast
  linarith
