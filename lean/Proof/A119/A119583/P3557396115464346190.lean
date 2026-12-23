import Prog.A119.A1195
import Mathlib.Tactic
import Mathlib.Algebra.Order.Group.Unbundled.Abs

open SequenceMachineLib


/-! A119583 is the absolute recurrence `a(n) = |a(n-1) - 2*a(n-2) + a(n-3)| - a(n-4)` with seeds
`0, 0, 0, 1` at program index 0 (OEIS index 1). From index 0 on, except `n = 1`, the value is
`8 * (n / 12)` plus a constant that depends only on `n % 12`, and it is constant on multiples of 3.
That closed form satisfies the absolute step, and it satisfies the order-12 relation coming from the
denominator `1 - 2x^3 + 2x^6 - 2x^9 + x^12`. The ordinary generating function is defined as that
relation, so the two programs agree. -/

local notation "recA" => A119583.P3225221707396225936.a
local notation "ogfA" => A119583.P3557396115464346190.a

private def num : List ℤ := [0, 0, 0, 1, 1, 1, -2, -2, -2, 1, 3, 5, 0, 2]
private def den : List ℤ := [1, 0, 0, -2, 0, 0, 2, 0, 0, -2, 0, 0, 1]

private def coeff (r : ℕ) (q : ℤ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 8 * q - 2
  | 2 => 8 * q
  | 3 => 1
  | 4 => 8 * q + 1
  | 5 => 8 * q + 1
  | 6 => 0
  | 7 => 8 * q
  | 8 => 8 * q
  | 9 => -1
  | 10 => 8 * q + 1
  | 11 => 8 * q + 3
  | _ => 0

/-- Closed form at the program index. `f 1 = 0` is the only seed the linear formula misses. -/
private def f (n : ℕ) : ℤ :=
  if n = 1 then 0 else coeff (n % 12) (↑(n / 12))

private theorem mod_add (q r : ℕ) (hr : r < 12) : (12 * q + r) % 12 = r := by
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem div_add (q r : ℕ) (hr : r < 12) : (12 * q + r) / 12 = q := by
  rw [Nat.mul_add_div (by decide) q r, Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem f_eq (n : ℕ) (hn : n ≠ 1) : f n = coeff (n % 12) (↑(n / 12)) := by
  simp [f, hn]

private theorem f_step (n : ℕ) (hn : 6 ≤ n) :
    |f (n - 1) - 2 * f (n - 2) + f (n - 3)| - f (n - 4) = f n := by
  match hr : n % 12 with
  | 0 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 0 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = (0 : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * (q - 1) + 11 := by omega
    have h0 : f (n - 1) = 8 * (q : ℤ) - 5 := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add (q - 1) 11 (by decide), div_add (q - 1) 11 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h1 : n - 2 = 12 * (q - 1) + 10 := by omega
    have h1 : f (n - 2) = 8 * (q : ℤ) - 7 := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add (q - 1) 10 (by decide), div_add (q - 1) 10 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h2 : n - 3 = 12 * (q - 1) + 9 := by omega
    have h2 : f (n - 3) = (-1 : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 9 (by decide), div_add (q - 1) 9 (by decide)]
      simp only [coeff]
    have e_h3 : n - 4 = 12 * (q - 1) + 8 := by omega
    have h3 : f (n - 4) = 8 * (q : ℤ) - 8 := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 8 (by decide), div_add (q - 1) 8 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have hsign : f (n - 1) - 2 * f (n - 2) + f (n - 3) ≤ (0 : ℤ) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonpos hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 1 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 1 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = 8 * (q : ℤ) - 2 := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 0 := by omega
    have h0 : f (n - 1) = (0 : ℤ) := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * (q - 1) + 11 := by omega
    have h1 : f (n - 2) = 8 * (q : ℤ) - 5 := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add (q - 1) 11 (by decide), div_add (q - 1) 11 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h2 : n - 3 = 12 * (q - 1) + 10 := by omega
    have h2 : f (n - 3) = 8 * (q : ℤ) - 7 := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 10 (by decide), div_add (q - 1) 10 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 4 = 12 * (q - 1) + 9 := by omega
    have h3 : f (n - 4) = (-1 : ℤ) := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 9 (by decide), div_add (q - 1) 9 (by decide)]
      simp only [coeff]
    have hsign : f (n - 1) - 2 * f (n - 2) + f (n - 3) ≤ (0 : ℤ) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonpos hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 2 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 2 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = 8 * (q : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 1 := by omega
    have h0 : f (n - 1) = 8 * (q : ℤ) - 2 := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * q + 0 := by omega
    have h1 : f (n - 2) = (0 : ℤ) := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 12 * (q - 1) + 11 := by omega
    have h2 : f (n - 3) = 8 * (q : ℤ) - 5 := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 11 (by decide), div_add (q - 1) 11 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 4 = 12 * (q - 1) + 10 := by omega
    have h3 : f (n - 4) = 8 * (q : ℤ) - 7 := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 10 (by decide), div_add (q - 1) 10 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have hsign : (0 : ℤ) ≤ f (n - 1) - 2 * f (n - 2) + f (n - 3) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonneg hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 3 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 3 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = (1 : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 3 (by decide), div_add q 3 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 2 := by omega
    have h0 : f (n - 1) = 8 * (q : ℤ) := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * q + 1 := by omega
    have h1 : f (n - 2) = 8 * (q : ℤ) - 2 := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 12 * q + 0 := by omega
    have h2 : f (n - 3) = (0 : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 4 = 12 * (q - 1) + 11 := by omega
    have h3 : f (n - 4) = 8 * (q : ℤ) - 5 := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 11 (by decide), div_add (q - 1) 11 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have hsign : f (n - 1) - 2 * f (n - 2) + f (n - 3) ≤ (0 : ℤ) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonpos hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 4 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 4 := by
      have := Nat.div_add_mod n 12
      omega
    have hfn : f n = 8 * (q : ℤ) + 1 := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 4 (by decide), div_add q 4 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 3 := by omega
    have h0 : f (n - 1) = (1 : ℤ) := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 3 (by decide), div_add q 3 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * q + 2 := by omega
    have h1 : f (n - 2) = 8 * (q : ℤ) := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 12 * q + 1 := by omega
    have h2 : f (n - 3) = 8 * (q : ℤ) - 2 := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 4 = 12 * q + 0 := by omega
    have h3 : f (n - 4) = (0 : ℤ) := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have hsign : f (n - 1) - 2 * f (n - 2) + f (n - 3) ≤ (0 : ℤ) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonpos hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 5 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 5 := by
      have := Nat.div_add_mod n 12
      omega
    have hfn : f n = 8 * (q : ℤ) + 1 := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 5 (by decide), div_add q 5 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 4 := by omega
    have h0 : f (n - 1) = 8 * (q : ℤ) + 1 := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 4 (by decide), div_add q 4 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * q + 3 := by omega
    have h1 : f (n - 2) = (1 : ℤ) := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 3 (by decide), div_add q 3 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 12 * q + 2 := by omega
    have h2 : f (n - 3) = 8 * (q : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 4 = 12 * q + 1 := by omega
    have h3 : f (n - 4) = 8 * (q : ℤ) - 2 := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have hsign : (0 : ℤ) ≤ f (n - 1) - 2 * f (n - 2) + f (n - 3) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonneg hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 6 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 6 := by
      have := Nat.div_add_mod n 12
      omega
    have hfn : f n = (0 : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 6 (by decide), div_add q 6 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 5 := by omega
    have h0 : f (n - 1) = 8 * (q : ℤ) + 1 := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 5 (by decide), div_add q 5 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * q + 4 := by omega
    have h1 : f (n - 2) = 8 * (q : ℤ) + 1 := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 4 (by decide), div_add q 4 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 12 * q + 3 := by omega
    have h2 : f (n - 3) = (1 : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 3 (by decide), div_add q 3 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 4 = 12 * q + 2 := by omega
    have h3 : f (n - 4) = 8 * (q : ℤ) := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have hsign : f (n - 1) - 2 * f (n - 2) + f (n - 3) ≤ (0 : ℤ) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonpos hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 7 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 7 := by
      have := Nat.div_add_mod n 12
      omega
    have hfn : f n = 8 * (q : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 7 (by decide), div_add q 7 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 6 := by omega
    have h0 : f (n - 1) = (0 : ℤ) := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 6 (by decide), div_add q 6 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * q + 5 := by omega
    have h1 : f (n - 2) = 8 * (q : ℤ) + 1 := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 5 (by decide), div_add q 5 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 12 * q + 4 := by omega
    have h2 : f (n - 3) = 8 * (q : ℤ) + 1 := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 4 (by decide), div_add q 4 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 4 = 12 * q + 3 := by omega
    have h3 : f (n - 4) = (1 : ℤ) := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add q 3 (by decide), div_add q 3 (by decide)]
      simp only [coeff] <;> try ring
    have hsign : f (n - 1) - 2 * f (n - 2) + f (n - 3) ≤ (0 : ℤ) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonpos hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 8 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 8 := by
      have := Nat.div_add_mod n 12
      omega
    have hfn : f n = 8 * (q : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 8 (by decide), div_add q 8 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 7 := by omega
    have h0 : f (n - 1) = 8 * (q : ℤ) := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 7 (by decide), div_add q 7 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * q + 6 := by omega
    have h1 : f (n - 2) = (0 : ℤ) := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 6 (by decide), div_add q 6 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 12 * q + 5 := by omega
    have h2 : f (n - 3) = 8 * (q : ℤ) + 1 := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 5 (by decide), div_add q 5 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 4 = 12 * q + 4 := by omega
    have h3 : f (n - 4) = 8 * (q : ℤ) + 1 := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add q 4 (by decide), div_add q 4 (by decide)]
      simp only [coeff] <;> try ring
    have hsign : (0 : ℤ) ≤ f (n - 1) - 2 * f (n - 2) + f (n - 3) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonneg hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 9 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 9 := by
      have := Nat.div_add_mod n 12
      omega
    have hfn : f n = (-1 : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 9 (by decide), div_add q 9 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 8 := by omega
    have h0 : f (n - 1) = 8 * (q : ℤ) := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 8 (by decide), div_add q 8 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * q + 7 := by omega
    have h1 : f (n - 2) = 8 * (q : ℤ) := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 7 (by decide), div_add q 7 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 12 * q + 6 := by omega
    have h2 : f (n - 3) = (0 : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 6 (by decide), div_add q 6 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 4 = 12 * q + 5 := by omega
    have h3 : f (n - 4) = 8 * (q : ℤ) + 1 := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add q 5 (by decide), div_add q 5 (by decide)]
      simp only [coeff] <;> try ring
    have hsign : f (n - 1) - 2 * f (n - 2) + f (n - 3) ≤ (0 : ℤ) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonpos hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 10 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 10 := by
      have := Nat.div_add_mod n 12
      omega
    have hfn : f n = 8 * (q : ℤ) + 1 := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 10 (by decide), div_add q 10 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 9 := by omega
    have h0 : f (n - 1) = (-1 : ℤ) := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 9 (by decide), div_add q 9 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * q + 8 := by omega
    have h1 : f (n - 2) = 8 * (q : ℤ) := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 8 (by decide), div_add q 8 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 12 * q + 7 := by omega
    have h2 : f (n - 3) = 8 * (q : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 7 (by decide), div_add q 7 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 4 = 12 * q + 6 := by omega
    have h3 : f (n - 4) = (0 : ℤ) := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add q 6 (by decide), div_add q 6 (by decide)]
      simp only [coeff] <;> try ring
    have hsign : f (n - 1) - 2 * f (n - 2) + f (n - 3) ≤ (0 : ℤ) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonpos hsign, h0, h1, h2, h3, hfn] <;> try ring
  | 11 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 11 := by
      have := Nat.div_add_mod n 12
      omega
    have hfn : f n = 8 * (q : ℤ) + 3 := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 11 (by decide), div_add q 11 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 1 = 12 * q + 10 := by omega
    have h0 : f (n - 1) = 8 * (q : ℤ) + 1 := by
      have hne : n - 1 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 10 (by decide), div_add q 10 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 12 * q + 9 := by omega
    have h1 : f (n - 2) = (-1 : ℤ) := by
      have hne : n - 2 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 9 (by decide), div_add q 9 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 12 * q + 8 := by omega
    have h2 : f (n - 3) = 8 * (q : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 8 (by decide), div_add q 8 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 4 = 12 * q + 7 := by omega
    have h3 : f (n - 4) = 8 * (q : ℤ) := by
      have hne : n - 4 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add q 7 (by decide), div_add q 7 (by decide)]
      simp only [coeff] <;> try ring
    have hsign : (0 : ℤ) ≤ f (n - 1) - 2 * f (n - 2) + f (n - 3) := by
      rw [h0, h1, h2]
      omega
    rw [abs_of_nonneg hsign, h0, h1, h2, h3, hfn] <;> try ring
  | m + 12 =>
    have hlt : n % 12 < 12 := Nat.mod_lt _ (by decide)
    omega

private theorem f_lin (n : ℕ) (hn : 14 ≤ n) :
    f n = 2 * f (n - 3) - 2 * f (n - 6) + 2 * f (n - 9) - f (n - 12) := by
  match hr : n % 12 with
  | 0 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 0 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = (0 : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * (q - 1) + 9 := by omega
    have h0 : f (n - 3) = (-1 : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add (q - 1) 9 (by decide), div_add (q - 1) 9 (by decide)]
      simp only [coeff]
    have e_h1 : n - 6 = 12 * (q - 1) + 6 := by omega
    have h1 : f (n - 6) = (0 : ℤ) := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add (q - 1) 6 (by decide), div_add (q - 1) 6 (by decide)]
      simp only [coeff]
    have e_h2 : n - 9 = 12 * (q - 1) + 3 := by omega
    have h2 : f (n - 9) = (1 : ℤ) := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 3 (by decide), div_add (q - 1) 3 (by decide)]
      simp only [coeff]
    have e_h3 : n - 12 = 12 * (q - 1) + 0 := by omega
    have h3 : f (n - 12) = (0 : ℤ) := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 0 (by decide), div_add (q - 1) 0 (by decide)]
      simp only [coeff]
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 1 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 1 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = 8 * (q : ℤ) - 2 := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * (q - 1) + 10 := by omega
    have h0 : f (n - 3) = 8 * (q : ℤ) - 7 := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add (q - 1) 10 (by decide), div_add (q - 1) 10 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h1 : n - 6 = 12 * (q - 1) + 7 := by omega
    have h1 : f (n - 6) = 8 * (q : ℤ) - 8 := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add (q - 1) 7 (by decide), div_add (q - 1) 7 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h2 : n - 9 = 12 * (q - 1) + 4 := by omega
    have h2 : f (n - 9) = 8 * (q : ℤ) - 7 := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 4 (by decide), div_add (q - 1) 4 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 12 = 12 * (q - 1) + 1 := by omega
    have h3 : f (n - 12) = 8 * (q : ℤ) - 10 := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 1 (by decide), div_add (q - 1) 1 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 2 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 2 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = 8 * (q : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * (q - 1) + 11 := by omega
    have h0 : f (n - 3) = 8 * (q : ℤ) - 5 := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add (q - 1) 11 (by decide), div_add (q - 1) 11 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h1 : n - 6 = 12 * (q - 1) + 8 := by omega
    have h1 : f (n - 6) = 8 * (q : ℤ) - 8 := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add (q - 1) 8 (by decide), div_add (q - 1) 8 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h2 : n - 9 = 12 * (q - 1) + 5 := by omega
    have h2 : f (n - 9) = 8 * (q : ℤ) - 7 := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 5 (by decide), div_add (q - 1) 5 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 12 = 12 * (q - 1) + 2 := by omega
    have h3 : f (n - 12) = 8 * (q : ℤ) - 8 := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 2 (by decide), div_add (q - 1) 2 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 3 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 3 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = (1 : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 3 (by decide), div_add q 3 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * q + 0 := by omega
    have h0 : f (n - 3) = (0 : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 6 = 12 * (q - 1) + 9 := by omega
    have h1 : f (n - 6) = (-1 : ℤ) := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add (q - 1) 9 (by decide), div_add (q - 1) 9 (by decide)]
      simp only [coeff]
    have e_h2 : n - 9 = 12 * (q - 1) + 6 := by omega
    have h2 : f (n - 9) = (0 : ℤ) := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 6 (by decide), div_add (q - 1) 6 (by decide)]
      simp only [coeff]
    have e_h3 : n - 12 = 12 * (q - 1) + 3 := by omega
    have h3 : f (n - 12) = (1 : ℤ) := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 3 (by decide), div_add (q - 1) 3 (by decide)]
      simp only [coeff]
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 4 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 4 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = 8 * (q : ℤ) + 1 := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 4 (by decide), div_add q 4 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * q + 1 := by omega
    have h0 : f (n - 3) = 8 * (q : ℤ) - 2 := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 6 = 12 * (q - 1) + 10 := by omega
    have h1 : f (n - 6) = 8 * (q : ℤ) - 7 := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add (q - 1) 10 (by decide), div_add (q - 1) 10 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h2 : n - 9 = 12 * (q - 1) + 7 := by omega
    have h2 : f (n - 9) = 8 * (q : ℤ) - 8 := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 7 (by decide), div_add (q - 1) 7 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 12 = 12 * (q - 1) + 4 := by omega
    have h3 : f (n - 12) = 8 * (q : ℤ) - 7 := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 4 (by decide), div_add (q - 1) 4 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 5 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 5 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = 8 * (q : ℤ) + 1 := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 5 (by decide), div_add q 5 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * q + 2 := by omega
    have h0 : f (n - 3) = 8 * (q : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 6 = 12 * (q - 1) + 11 := by omega
    have h1 : f (n - 6) = 8 * (q : ℤ) - 5 := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add (q - 1) 11 (by decide), div_add (q - 1) 11 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h2 : n - 9 = 12 * (q - 1) + 8 := by omega
    have h2 : f (n - 9) = 8 * (q : ℤ) - 8 := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 8 (by decide), div_add (q - 1) 8 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 12 = 12 * (q - 1) + 5 := by omega
    have h3 : f (n - 12) = 8 * (q : ℤ) - 7 := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 5 (by decide), div_add (q - 1) 5 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 6 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 6 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = (0 : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 6 (by decide), div_add q 6 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * q + 3 := by omega
    have h0 : f (n - 3) = (1 : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 3 (by decide), div_add q 3 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 6 = 12 * q + 0 := by omega
    have h1 : f (n - 6) = (0 : ℤ) := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 9 = 12 * (q - 1) + 9 := by omega
    have h2 : f (n - 9) = (-1 : ℤ) := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 9 (by decide), div_add (q - 1) 9 (by decide)]
      simp only [coeff]
    have e_h3 : n - 12 = 12 * (q - 1) + 6 := by omega
    have h3 : f (n - 12) = (0 : ℤ) := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 6 (by decide), div_add (q - 1) 6 (by decide)]
      simp only [coeff]
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 7 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 7 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = 8 * (q : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 7 (by decide), div_add q 7 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * q + 4 := by omega
    have h0 : f (n - 3) = 8 * (q : ℤ) + 1 := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 4 (by decide), div_add q 4 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 6 = 12 * q + 1 := by omega
    have h1 : f (n - 6) = 8 * (q : ℤ) - 2 := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 9 = 12 * (q - 1) + 10 := by omega
    have h2 : f (n - 9) = 8 * (q : ℤ) - 7 := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 10 (by decide), div_add (q - 1) 10 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 12 = 12 * (q - 1) + 7 := by omega
    have h3 : f (n - 12) = 8 * (q : ℤ) - 8 := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 7 (by decide), div_add (q - 1) 7 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 8 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 8 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = 8 * (q : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 8 (by decide), div_add q 8 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * q + 5 := by omega
    have h0 : f (n - 3) = 8 * (q : ℤ) + 1 := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 5 (by decide), div_add q 5 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 6 = 12 * q + 2 := by omega
    have h1 : f (n - 6) = 8 * (q : ℤ) := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 9 = 12 * (q - 1) + 11 := by omega
    have h2 : f (n - 9) = 8 * (q : ℤ) - 5 := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add (q - 1) 11 (by decide), div_add (q - 1) 11 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 12 = 12 * (q - 1) + 8 := by omega
    have h3 : f (n - 12) = 8 * (q : ℤ) - 8 := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 8 (by decide), div_add (q - 1) 8 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 9 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 9 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = (-1 : ℤ) := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 9 (by decide), div_add q 9 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * q + 6 := by omega
    have h0 : f (n - 3) = (0 : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 6 (by decide), div_add q 6 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 6 = 12 * q + 3 := by omega
    have h1 : f (n - 6) = (1 : ℤ) := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 3 (by decide), div_add q 3 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 9 = 12 * q + 0 := by omega
    have h2 : f (n - 9) = (0 : ℤ) := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 12 = 12 * (q - 1) + 9 := by omega
    have h3 : f (n - 12) = (-1 : ℤ) := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 9 (by decide), div_add (q - 1) 9 (by decide)]
      simp only [coeff]
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 10 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 10 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = 8 * (q : ℤ) + 1 := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 10 (by decide), div_add q 10 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * q + 7 := by omega
    have h0 : f (n - 3) = 8 * (q : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 7 (by decide), div_add q 7 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 6 = 12 * q + 4 := by omega
    have h1 : f (n - 6) = 8 * (q : ℤ) + 1 := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 4 (by decide), div_add q 4 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 9 = 12 * q + 1 := by omega
    have h2 : f (n - 9) = 8 * (q : ℤ) - 2 := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 12 = 12 * (q - 1) + 10 := by omega
    have h3 : f (n - 12) = 8 * (q : ℤ) - 7 := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 10 (by decide), div_add (q - 1) 10 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | 11 =>
    set q : ℕ := n / 12
    have hn_eq : n = 12 * q + 11 := by
      have := Nat.div_add_mod n 12
      omega
    have hqpos : 0 < q := by omega
    have hfn : f n = 8 * (q : ℤ) + 3 := by
      have hne : n ≠ 1 := by omega
      rw [f_eq _ hne, hn_eq, mod_add q 11 (by decide), div_add q 11 (by decide)]
      simp only [coeff] <;> try ring
    have e_h0 : n - 3 = 12 * q + 8 := by omega
    have h0 : f (n - 3) = 8 * (q : ℤ) := by
      have hne : n - 3 ≠ 1 := by omega
      rw [f_eq _ hne, e_h0, mod_add q 8 (by decide), div_add q 8 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 6 = 12 * q + 5 := by omega
    have h1 : f (n - 6) = 8 * (q : ℤ) + 1 := by
      have hne : n - 6 ≠ 1 := by omega
      rw [f_eq _ hne, e_h1, mod_add q 5 (by decide), div_add q 5 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 9 = 12 * q + 2 := by omega
    have h2 : f (n - 9) = 8 * (q : ℤ) := by
      have hne : n - 9 ≠ 1 := by omega
      rw [f_eq _ hne, e_h2, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have e_h3 : n - 12 = 12 * (q - 1) + 11 := by omega
    have h3 : f (n - 12) = 8 * (q : ℤ) - 5 := by
      have hne : n - 12 ≠ 1 := by omega
      rw [f_eq _ hne, e_h3, mod_add (q - 1) 11 (by decide), div_add (q - 1) 11 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, hfn] <;> try ring
  | m + 12 =>
    have hlt : n % 12 < 12 := Nat.mod_lt _ (by decide)
    omega

private theorem rec_step (n : ℕ) (hn : 4 ≤ n) :
    recA n = |recA (n - 1) - 2 * recA (n - 2) + recA (n - 3)| - recA (n - 4) := by
  rw [show recA n = rec [0, 0, 0, 1]
      (fun n a => |a (n - 1) - 2 * a (n - 2) + a (n - 3)| - a (n - 4)) n by rfl]
  rw [rec_of_le _ _ (by simpa using hn)]
  have h1 : n - 1 < n := by omega
  have h2 : n - 2 < n := by omega
  have h3 : n - 3 < n := by omega
  have h4 : n - 4 < n := by omega
  simp [h1, h2, h3, h4, A119583.P3225221707396225936.a]

private theorem rec_base (n : ℕ) (hn : n < 4) : recA n = f n := by
  interval_cases n
  · simp only [A119583.P3225221707396225936.a]
    rw [rec_of_lt _ _ (by decide)]
    simp [f, coeff]
  · simp only [A119583.P3225221707396225936.a]
    rw [rec_of_lt _ _ (by decide)]
    simp [f, coeff]
  · simp only [A119583.P3225221707396225936.a]
    rw [rec_of_lt _ _ (by decide)]
    simp [f, coeff]
  · simp only [A119583.P3225221707396225936.a]
    rw [rec_of_lt _ _ (by decide)]
    simp [f, coeff]

private theorem rec_eq_f (n : ℕ) : recA n = f n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h4 : n < 4
    · exact rec_base n h4
    · rw [rec_step n (by omega)]
      rw [ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
      by_cases h6 : n < 6
      · interval_cases n <;> simp [f, coeff] <;> norm_num
      · exact f_step n (by omega)

private theorem ogf_unfold (n : ℕ) :
    ogfA n = num.getD n 0 - ∑ i ∈ Finset.range n, den.getD (n - i) 0 * ogfA i := by
  have houter : ogfA n = ogf num den n := by
    simp [A119583.P3557396115464346190.a, memo_apply, num, den]
  rw [houter, ogf_apply]
  refine congrArg (fun t => num.getD n 0 - t) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [A119583.P3557396115464346190.a, memo_apply, num, den]

private theorem den_get (k : ℕ) :
    den.getD k 0 =
      if k = 0 then 1 else if k = 3 then -2 else if k = 6 then 2
      else if k = 9 then -2 else if k = 12 then 1 else 0 := by
  by_cases hk : k < 13
  · interval_cases k <;> decide
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [den]; omega)]
    have hk0 : k ≠ 0 := by omega
    have hk3 : k ≠ 3 := by omega
    have hk6 : k ≠ 6 := by omega
    have hk9 : k ≠ 9 := by omega
    have hk12 : k ≠ 12 := by omega
    rw [if_neg hk0, if_neg hk3, if_neg hk6, if_neg hk9, if_neg hk12]
    rfl

private theorem num_zero (n : ℕ) (hn : 14 ≤ n) : num.getD n 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [num]; omega)]
  rfl

private theorem sum_den (n : ℕ) (hn : 14 ≤ n) (a : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, den.getD (n - i) 0 * a i) =
      -2 * a (n - 3) + 2 * a (n - 6) - 2 * a (n - 9) + a (n - 12) := by
  let s : Finset ℕ := {n - 3, n - 6, n - 9, n - 12}
  have hsub : s ⊆ Finset.range n := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals
      simp [Finset.mem_range]
      omega
  have hzero : ∀ x ∈ Finset.range n, x ∉ s → den.getD (n - x) 0 * a x = 0 := by
    intro x hx hnot
    have hxlt : x < n := Finset.mem_range.mp hx
    have h3 : n - x ≠ 3 := by
      intro h
      apply hnot
      have : x = n - 3 := by omega
      simp [s, this]
    have h6 : n - x ≠ 6 := by
      intro h
      apply hnot
      have : x = n - 6 := by omega
      simp [s, this]
    have h9 : n - x ≠ 9 := by
      intro h
      apply hnot
      have : x = n - 9 := by omega
      simp [s, this]
    have h12 : n - x ≠ 12 := by
      intro h
      apply hnot
      have : x = n - 12 := by omega
      simp [s, this]
    have hden : den.getD (n - x) 0 = 0 := by
      rw [den_get]
      have h0 : n - x ≠ 0 := by omega
      rw [if_neg h0, if_neg h3, if_neg h6, if_neg h9, if_neg h12]
    rw [hden]
    simp
  rw [(Finset.sum_subset hsub hzero).symm]
  have d1 : n - 3 ∉ ({n - 6, n - 9, n - 12} : Finset ℕ) := by simp; omega
  have d2 : n - 6 ∉ ({n - 9, n - 12} : Finset ℕ) := by simp; omega
  have d3 : n - 9 ∉ ({n - 12} : Finset ℕ) := by simp; omega
  simp only [s, Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_insert d3, Finset.sum_singleton]
  have e3 : n - (n - 3) = 3 := by omega
  have e6 : n - (n - 6) = 6 := by omega
  have e9 : n - (n - 9) = 9 := by omega
  have e12 : n - (n - 12) = 12 := by omega
  rw [e3, e6, e9, e12]
  have c3 : den.getD 3 0 = -2 := by decide
  have c6 : den.getD 6 0 = 2 := by decide
  have c9 : den.getD 9 0 = -2 := by decide
  have c12 : den.getD 12 0 = 1 := by decide
  rw [c3, c6, c9, c12]
  ring

private theorem ogf_f_0 : ogfA 0 = f 0 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  decide
private theorem ogf_f_1 : ogfA 1 = f 1 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0]
  decide
private theorem ogf_f_2 : ogfA 2 = f 2 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1]
  decide
private theorem ogf_f_3 : ogfA 3 = f 3 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2]
  decide
private theorem ogf_f_4 : ogfA 4 = f 4 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3]
  decide
private theorem ogf_f_5 : ogfA 5 = f 5 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4]
  decide
private theorem ogf_f_6 : ogfA 6 = f 6 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4, ogf_f_5]
  decide
private theorem ogf_f_7 : ogfA 7 = f 7 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4, ogf_f_5, ogf_f_6]
  decide
private theorem ogf_f_8 : ogfA 8 = f 8 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4, ogf_f_5, ogf_f_6, ogf_f_7]
  decide
private theorem ogf_f_9 : ogfA 9 = f 9 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4, ogf_f_5, ogf_f_6, ogf_f_7, ogf_f_8]
  decide
private theorem ogf_f_10 : ogfA 10 = f 10 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4, ogf_f_5, ogf_f_6, ogf_f_7, ogf_f_8, ogf_f_9]
  decide
private theorem ogf_f_11 : ogfA 11 = f 11 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4, ogf_f_5, ogf_f_6, ogf_f_7, ogf_f_8, ogf_f_9, ogf_f_10]
  decide
private theorem ogf_f_12 : ogfA 12 = f 12 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4, ogf_f_5, ogf_f_6, ogf_f_7, ogf_f_8, ogf_f_9, ogf_f_10, ogf_f_11]
  decide
private theorem ogf_f_13 : ogfA 13 = f 13 := by
  rw [ogf_unfold]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4, ogf_f_5, ogf_f_6, ogf_f_7, ogf_f_8, ogf_f_9, ogf_f_10, ogf_f_11, ogf_f_12]
  decide

private theorem ogf_eq_f (n : ℕ) : ogfA n = f n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 14
    · interval_cases n <;> simp [ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4, ogf_f_5, ogf_f_6, ogf_f_7, ogf_f_8, ogf_f_9, ogf_f_10, ogf_f_11, ogf_f_12, ogf_f_13]
    · rw [ogf_unfold, num_zero n (by omega), sum_den n (by omega) ogfA]
      rw [ih (n - 3) (by omega), ih (n - 6) (by omega), ih (n - 9) (by omega), ih (n - 12) (by omega)]
      rw [f_lin n (by omega)] <;> try ring

/-- `ogf((x^3+x^4+x^5-2x^6-2x^7-2x^8+x^9+3x^10+5x^11+2x^13)/(1-2x^3+2x^6-2x^9+x^12))` -/
theorem A119583.P3557396115464346190.correct : A119583.P3557396115464346190.Spec := by
  intro n
  have hseq : A119583 (n + 1) = recA n := by
    simp [A119583, Nat.add_sub_cancel]
  rw [hseq, rec_eq_f, ogf_eq_f]

