import Prog.A387.A3879
import Proof.Lib.OgfRec

open SequenceMachineLib

/-! The canonical program of A387939 is `A049611(n+2)-A079282(n+1)`. A049611 is the generating function
`x*(1-x)^2/(1-2*x)^3`, and A079282 is `(n-1)*2^n+A000045(n+3)`. -/

local notation "gf" => ogf [0, 1, -2, 1] [1, -6, 12, -8]

private theorem gf_step (n : ℕ) : gf (n + 5) = 6 * gf (n + 4) - 12 * gf (n + 3) + 8 * gf (n + 2) := by
  rw [SequenceProof.ogf_eq_lags _ _ (n + 5) (by simp) (by simp)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_add, show n + 5 - 1 = n + 4 by omega,
    show n + 5 - 2 = n + 3 by omega, show n + 5 - 3 = n + 2 by omega]
  ring

private theorem four_mul_gf (n : ℕ) : 4 * gf (n + 2) = 2 ^ n * ((n : ℤ) ^ 2 + 9 * n + 16) := by
  have o0 : gf 0 = 0 := by rw [ogf_apply]; simp
  have o1 : gf 1 = 1 := by rw [ogf_apply]; simp [o0]
  have o2 : gf 2 = 4 := by rw [ogf_apply]; simp [Finset.sum_range_succ, o0, o1]
  have o3 : gf 3 = 13 := by rw [ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2]
  have o4 : gf 4 = 38 := by rw [ogf_apply]; simp [Finset.sum_range_succ, o0, o1, o2, o3]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [o2]
    | 1 => norm_num [o3]
    | 2 => norm_num [o4]
    | n + 3 =>
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      have h2 := ih (n + 2) (by omega)
      rw [show n + 3 + 2 = n + 5 by omega, gf_step]
      push_cast at *
      linear_combination 6 * h2 - 12 * h1 + 8 * h0

/-- A387939: the name formula, `2^n*(n^2/4+n/4+4) - F(n+4)` with the Fibonacci numbers F. -/
theorem A387939.anchor (n : ℕ) :
    (A387939 n : ℚ) = 2 ^ n * ((n : ℚ) ^ 2 / 4 + (n : ℚ) / 4 + 4) - (A000045 (n + 4) : ℚ) := by
  have h : (4 : ℚ) * (gf (n + 2) : ℚ) = 2 ^ n * ((n : ℚ) ^ 2 + 9 * n + 16) := by exact_mod_cast four_mul_gf n
  simp only [A387939, A387939.P1854000045561914536.a, A049611, A049611.P9845609520617594600.a, A079282,
    A079282.P9213534698011007782.a, memo_apply, show n + 1 + 3 = n + 4 by omega]
  push_cast
  rw [pow_succ]
  linear_combination h / 4
