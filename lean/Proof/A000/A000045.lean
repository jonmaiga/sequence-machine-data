import Prog.A000.A0000
import Mathlib.Data.Nat.Fib.Basic

open SequenceMachineLib

/-! The canonical program of A000045 is `a(n-1)+a(n-2)` with `a(0..1) = 0, 1`. -/

local notation "fib2" => A000045.P1633355882836688186.a

private theorem fib2_step (n : ℕ) : fib2 (n + 2) = fib2 (n + 1) + fib2 n := by
  simp only [A000045.P1633355882836688186.a]
  rw [rec_of_le _ _ (by simp)]
  simp

private theorem fib2_eq_fib (n : ℕ) : fib2 n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 => simp [A000045.P1633355882836688186.a, rec_of_lt]
    | n + 2 =>
      rw [fib2_step, ih (n + 1) (by omega), ih n (by omega), Nat.fib_add_two, Nat.add_comm]

/-- A000045 is the Fibonacci sequence `Nat.fib`. -/
theorem A000045.anchor (n : ℕ) : A000045 n = (Nat.fib n : ℤ) := by
  simp [A000045, fib2_eq_fib]
