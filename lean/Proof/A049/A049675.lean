import Prog.A049.A0496
import Proof.A000.A000045

open SequenceMachineLib

/-! The canonical program of A049675 is `A000045(n-1)+3*a(n-1)+a(n-1)+a(n-2)` with `a(0..1) = 0, 1`. -/

local notation "prog" => A049675.P16354239082278843975.a

private theorem prog_step (n : ℕ) :
    prog (n + 2) = A000045 (n + 1) + 3 * prog (n + 1) + (prog (n + 1) + prog n) := by
  conv_lhs => rw [A049675.P16354239082278843975.a, rec_of_le _ _ (by simp)]
  simp [A049675.P16354239082278843975.a]

private theorem fib_step (n : ℕ) : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
  exact_mod_cast Nat.fib_add_two

private theorem three_mul_prog (n : ℕ) : 3 * prog n = 2 * A000045 (3 * n) - A000045 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A049675.P16354239082278843975.a, rec_of_lt, A000045.anchor]
  | one => simp [A049675.P16354239082278843975.a, rec_of_lt, A000045.anchor, Nat.fib_add_two]
  | more n h0 h1 =>
    rw [prog_step]
    simp only [A000045.anchor] at *
    have e0 := fib_step n
    have e1 := fib_step (3 * n)
    have e2 := fib_step (3 * n + 1)
    have e3 := fib_step (3 * n + 2)
    have e4 := fib_step (3 * n + 3)
    have e5 := fib_step (3 * n + 4)
    ring_nf at *
    linarith

/-- A049675: the name formula, `(2*F(3*n) - F(n))/3` with the Fibonacci numbers F. -/
theorem A049675.anchor (n : ℕ) :
    (A049675 n : ℚ) = (2 * (A000045 (3 * n) : ℚ) - (A000045 n : ℚ)) / 3 := by
  have h : (3 : ℚ) * (prog n : ℚ) = 2 * A000045 (3 * n) - A000045 n := by exact_mod_cast three_mul_prog n
  simp only [A049675]
  linarith
