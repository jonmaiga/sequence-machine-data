import Prog.A220.A2208
import Proof.A000.A000045

open SequenceMachineLib

/-! The canonical program of A220888 is `A163250(n+1)-A006003(n)`. A163250 is `A000045(n+6)-(n^2+4*n+8)`, and A006003 is
`3*a(n-1)-3*a(n-2)+a(n-3)+3` with `a(0..2) = 0, 1, 5`, which is `n*(n^2+1)/2`. -/

local notation "cube" => A006003.P11212673743670392388.a

private theorem cube_step (n : ℕ) :
    cube (n + 3) = 3 * cube (n + 2) - 3 * cube (n + 1) + cube n + 3 := by
  conv_lhs => rw [A006003.P11212673743670392388.a, rec_of_le _ _ (by simp)]
  simp [A006003.P11212673743670392388.a]

private theorem two_mul_cube (n : ℕ) : 2 * cube n = (n : ℤ) ^ 3 + n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 => simp [A006003.P11212673743670392388.a, rec_of_lt]
    | n + 3 =>
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      have h2 := ih (n + 2) (by omega)
      rw [cube_step]
      push_cast at *
      linarith

/-- A220888: the name formula, `F(n+7) - (1/2)*(n^3+2*n^2+13*n+26)` with the Fibonacci numbers F. -/
theorem A220888.anchor (n : ℕ) :
    (A220888 n : ℚ) = (A000045 (n + 7) : ℚ) - 1 / 2 * ((n : ℚ) ^ 3 + 2 * (n : ℚ) ^ 2 + 13 * (n : ℚ) + 26) := by
  have h : (2 : ℚ) * (cube n : ℚ) = (n : ℚ) ^ 3 + n := by exact_mod_cast two_mul_cube n
  simp only [A220888, A220888.P12416441599671793666.a, A163250, A163250.P709852108617925705.a, A006003, memo_apply]
  push_cast
  linarith
