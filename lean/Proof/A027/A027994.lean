import Prog.A027.A0279
import Proof.A000.A000045

open SequenceMachineLib

/-! The canonical program of A027994 is `A000045(2*n)+a(n-1)+a(n-2)` with `a(0..1) = 1, 2`. -/

local notation "prog" => A027994.P10202381450971588503.a

private theorem prog_step (n : ℕ) : prog (n + 2) = A000045 (2 * (n + 2)) + (prog (n + 1) + prog n) := by
  conv_lhs => rw [A027994.P10202381450971588503.a, rec_of_le _ _ (by simp)]
  simp [A027994.P10202381450971588503.a]

private theorem fib_step (n : ℕ) : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
  exact_mod_cast Nat.fib_add_two

private theorem two_mul_prog (n : ℕ) : 2 * prog n = A000045 (2 * n + 3) - A000045 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A027994.P10202381450971588503.a, rec_of_lt, A000045.anchor, Nat.fib_add_two]
  | one => simp [A027994.P10202381450971588503.a, rec_of_lt, A000045.anchor, Nat.fib_add_two]
  | more n h0 h1 =>
    rw [prog_step]
    simp only [A000045.anchor] at *
    have e1 := fib_step n
    have e2 := fib_step (2 * n + 3)
    have e3 := fib_step (2 * n + 4)
    have e4 := fib_step (2 * n + 5)
    ring_nf at *
    linarith

/-- A027994: the name formula, `(F(2n+3) - F(n))/2` with the Fibonacci numbers F. -/
theorem A027994.anchor (n : ℕ) :
    (A027994 n : ℚ) = ((A000045 (2 * n + 3) : ℚ) - (A000045 n : ℚ)) / 2 := by
  have h : (2 : ℚ) * (prog n : ℚ) = A000045 (2 * n + 3) - A000045 n := by exact_mod_cast two_mul_prog n
  simp only [A027994]
  linarith
