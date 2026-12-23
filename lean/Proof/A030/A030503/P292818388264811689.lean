import Prog.A030.A0305
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.Order.Floor.Ring

open SequenceMachineLib


/-! A030503 at offset 3 is `1 + floor(8 * C(n+3, 3) / (2n+7))`. That quotient is the
quasi-polynomial `6q^2 + B(r) q + C(r)` on `n = 3q + r`, because dividing the cubic by the linear
denominator leaves a positive remainder smaller than the denominator. The same quadratic satisfies
the order-5 relation of the denominator `1 - 2x + x^2 - x^3 + 2x^4 - x^5`, which is how the
ordinary generating function is defined. -/

local notation "ogfA" => A030503.P292818388264811689.a
local notation "canon" => A030503.P6477364905189183250.a

private def num : List ℤ := [2, 0, 2, -1, 1]
private def den : List ℤ := [1, -2, 1, -1, 2, -1]

private def coeff (r : ℕ) (q : ℤ) : ℤ :=
  match r with
  | 0 => 6 * q * q + 5 * q + 2
  | 1 => 6 * q * q + 9 * q + 4
  | 2 => 6 * q * q + 13 * q + 8
  | _ => 0

private def f (n : ℕ) : ℤ :=
  coeff (n % 3) (↑(n / 3))

private theorem f_def (n : ℕ) : f n = coeff (n % 3) (↑(n / 3)) := rfl

private theorem mod_add (q r : ℕ) (hr : r < 3) : (3 * q + r) % 3 = r := by
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem div_add (q r : ℕ) (hr : r < 3) : (3 * q + r) / 3 = q := by
  rw [Nat.mul_add_div (by decide) q r, Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem asc3 (n : ℕ) :
    (n + 1).ascFactorial 3 = (n + 1) * (n + 2) * (n + 3) := by
  rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, Nat.ascFactorial_succ, Nat.ascFactorial_zero] <;> try ring

private theorem choose_prod (n : ℕ) :
    Nat.choose (n + 3) 3 * 6 = (n + 1) * (n + 2) * (n + 3) := by
  have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ n + 3)
  have hf : Nat.factorial 3 = 6 := by decide
  have hfac : n.factorial * (n + 1).ascFactorial 3 = (n + 3).factorial :=
    Nat.factorial_mul_ascFactorial n 3
  rw [asc3 n] at hfac
  rw [hf] at hmul
  rw [← hfac] at hmul
  rw [show n + 3 - 3 = n by omega] at hmul
  have hpos : 0 < n.factorial := Nat.factorial_pos n
  have hre : (Nat.choose (n + 3) 3 * 6) * n.factorial
      = ((n + 1) * (n + 2) * (n + 3)) * n.factorial := by
    rw [hmul]
    exact Nat.mul_comm _ _
  exact Nat.eq_of_mul_eq_mul_right hpos hre

private theorem rat_eq (n : ℕ) :
    (8 * Nat.choose (n + 3) 3 : ℚ) / (2 * (n + 3) + 1 : ℚ) =
      (4 * ((n + 1) * (n + 2) * (n + 3) : ℚ)) / (3 * (2 * (n : ℚ) + 7)) := by
  have hprod := choose_prod n
  have hdvd : 6 ∣ (n + 1) * (n + 2) * (n + 3) := by
    refine ⟨Nat.choose (n + 3) 3, ?_⟩
    rw [← hprod]
    exact Nat.mul_comm _ _
  have hdiv : (n + 1) * (n + 2) * (n + 3) = 6 * Nat.choose (n + 3) 3 := by
    rw [← hprod]
    exact Nat.mul_comm _ _
  have hquot : Nat.choose (n + 3) 3 = (n + 1) * (n + 2) * (n + 3) / 6 :=
    (Nat.div_eq_of_eq_mul_right (by decide : 0 < 6) hdiv).symm
  rw [hquot, Nat.cast_div hdvd (by norm_num : (6 : ℚ) ≠ 0)]
  push_cast
  field_simp <;> try ring

private theorem floor_of_div (z num den : ℤ) (hden : 0 < den)
    (hle : z * den ≤ num) (hlt : num < (z + 1) * den) :
    ⌊(num : ℚ) / (den : ℚ)⌋ = z := by
  have hdenQ : (0 : ℚ) < den := by exact_mod_cast hden
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · exact (le_div_iff₀ hdenQ).2 (by exact_mod_cast hle)
  · have hstep : (num : ℚ) / den < (z + 1 : ℤ) :=
      (div_lt_iff₀ hdenQ).2 (by exact_mod_cast hlt)
    simpa [Int.cast_add, Int.cast_one] using hstep

private theorem floor_closed (n : ℕ) :
    ⌊((4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3))) : ℚ)
        / ((3 * (2 * (n : ℤ) + 7)) : ℚ)⌋ = f n - 1 := by
  match hmod : n % 3 with
  | 0 =>
    set q : ℕ := n / 3
    have hn_eq : n = 3 * q + 0 := by
      have := Nat.div_add_mod n 3
      omega
    have hz : f n - 1 = 6 * (q : ℤ) * (q : ℤ) + 5 * (q : ℤ) + 1 := by
      rw [hn_eq, f_def, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have hnZ : (n : ℤ) = 3 * (q : ℤ) + 0 := by exact_mod_cast hn_eq
    have hdiff : (4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)))
        - (6 * (q : ℤ) * (q : ℤ) + 5 * (q : ℤ) + 1) * (3 * (2 * (n : ℤ) + 7)) = 9 * (q : ℤ) + 3 := by
      rw [hnZ]; ring
    have hslack : ((6 * (q : ℤ) * (q : ℤ) + 5 * (q : ℤ) + 1) + 1) * (3 * (2 * (n : ℤ) + 7))
        - (4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3))) = 9 * (q : ℤ) + 18 := by
      rw [hnZ]; ring
    have hle : (f n - 1) * (3 * (2 * (n : ℤ) + 7))
        ≤ 4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)) := by
      rw [hz]; linarith
    have hlt : 4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3))
        < ((f n - 1) + 1) * (3 * (2 * (n : ℤ) + 7)) := by
      rw [hz]; linarith
    have hfloor :=
      floor_of_div (f n - 1)
        (4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)))
        (3 * (2 * (n : ℤ) + 7)) (by omega) hle hlt
    convert hfloor using 1
    push_cast
    rfl
  | 1 =>
    set q : ℕ := n / 3
    have hn_eq : n = 3 * q + 1 := by
      have := Nat.div_add_mod n 3
      omega
    have hz : f n - 1 = 6 * (q : ℤ) * (q : ℤ) + 9 * (q : ℤ) + 3 := by
      rw [hn_eq, f_def, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have hnZ : (n : ℤ) = 3 * (q : ℤ) + 1 := by exact_mod_cast hn_eq
    have hdiff : (4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)))
        - (6 * (q : ℤ) * (q : ℤ) + 9 * (q : ℤ) + 3) * (3 * (2 * (n : ℤ) + 7)) = 15 * (q : ℤ) + 15 := by
      rw [hnZ]; ring
    have hslack : ((6 * (q : ℤ) * (q : ℤ) + 9 * (q : ℤ) + 3) + 1) * (3 * (2 * (n : ℤ) + 7))
        - (4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3))) = 3 * (q : ℤ) + 12 := by
      rw [hnZ]; ring
    have hle : (f n - 1) * (3 * (2 * (n : ℤ) + 7))
        ≤ 4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)) := by
      rw [hz]; linarith
    have hlt : 4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3))
        < ((f n - 1) + 1) * (3 * (2 * (n : ℤ) + 7)) := by
      rw [hz]; linarith
    have hfloor :=
      floor_of_div (f n - 1)
        (4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)))
        (3 * (2 * (n : ℤ) + 7)) (by omega) hle hlt
    convert hfloor using 1
    push_cast
    rfl
  | 2 =>
    set q : ℕ := n / 3
    have hn_eq : n = 3 * q + 2 := by
      have := Nat.div_add_mod n 3
      omega
    have hz : f n - 1 = 6 * (q : ℤ) * (q : ℤ) + 13 * (q : ℤ) + 7 := by
      rw [hn_eq, f_def, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have hnZ : (n : ℤ) = 3 * (q : ℤ) + 2 := by exact_mod_cast hn_eq
    have hdiff : (4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)))
        - (6 * (q : ℤ) * (q : ℤ) + 13 * (q : ℤ) + 7) * (3 * (2 * (n : ℤ) + 7)) = 9 * (q : ℤ) + 9 := by
      rw [hnZ]; ring
    have hslack : ((6 * (q : ℤ) * (q : ℤ) + 13 * (q : ℤ) + 7) + 1) * (3 * (2 * (n : ℤ) + 7))
        - (4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3))) = 9 * (q : ℤ) + 24 := by
      rw [hnZ]; ring
    have hle : (f n - 1) * (3 * (2 * (n : ℤ) + 7))
        ≤ 4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)) := by
      rw [hz]; linarith
    have hlt : 4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3))
        < ((f n - 1) + 1) * (3 * (2 * (n : ℤ) + 7)) := by
      rw [hz]; linarith
    have hfloor :=
      floor_of_div (f n - 1)
        (4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)))
        (3 * (2 * (n : ℤ) + 7)) (by omega) hle hlt
    convert hfloor using 1
    push_cast
    rfl
  | m + 3 =>
    have hlt : n % 3 < 3 := Nat.mod_lt _ (by decide)
    omega


private theorem canon_eq_f (n : ℕ) : canon n = f n := by
  simp only [A030503.P6477364905189183250.a, memo_apply]
  rw [rat_eq]
  have hbridge :
      (4 * ((n + 1) * (n + 2) * (n + 3) : ℚ)) / (3 * (2 * (n : ℚ) + 7))
      = ((4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3))) : ℚ)
        / ((3 * (2 * (n : ℤ) + 7)) : ℚ) := by
    push_cast
    rfl
  rw [hbridge, floor_closed]
  ring

private theorem f_lin (n : ℕ) (hn : 5 ≤ n) :
    f n = 2 * f (n - 1) - f (n - 2) + f (n - 3) - 2 * f (n - 4) + f (n - 5) := by
  match hmod : n % 3 with
  | 0 =>
    set q : ℕ := n / 3
    have hn_eq : n = 3 * q + 0 := by
      have := Nat.div_add_mod n 3
      omega
    have hfn : f n = 6 * (q : ℤ) * (q : ℤ) + (5) * (q : ℤ) + (2) := by
      rw [hn_eq, f_def, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have hqpos : 0 < q := by omega
    have e_h0 : n - 1 = 3 * (q - 1) + 2 := by omega
    have h0 : f (n - 1) = 6 * (q : ℤ) * (q : ℤ) + (1) * (q : ℤ) + (1) := by
      rw [e_h0, f_def, mod_add (q - 1) 2 (by decide), div_add (q - 1) 2 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h1 : n - 2 = 3 * (q - 1) + 1 := by omega
    have h1 : f (n - 2) = 6 * (q : ℤ) * (q : ℤ) + (-3) * (q : ℤ) + (1) := by
      rw [e_h1, f_def, mod_add (q - 1) 1 (by decide), div_add (q - 1) 1 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h2 : n - 3 = 3 * (q - 1) + 0 := by omega
    have h2 : f (n - 3) = 6 * (q : ℤ) * (q : ℤ) + (-7) * (q : ℤ) + (3) := by
      rw [e_h2, f_def, mod_add (q - 1) 0 (by decide), div_add (q - 1) 0 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 4 = 3 * (q - 2) + 2 := by omega
    have h3 : f (n - 4) = 6 * (q : ℤ) * (q : ℤ) + (-11) * (q : ℤ) + (6) := by
      rw [e_h3, f_def, mod_add (q - 2) 2 (by decide), div_add (q - 2) 2 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h4 : n - 5 = 3 * (q - 2) + 1 := by omega
    have h4 : f (n - 5) = 6 * (q : ℤ) * (q : ℤ) + (-15) * (q : ℤ) + (10) := by
      rw [e_h4, f_def, mod_add (q - 2) 1 (by decide), div_add (q - 2) 1 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, h4, hfn] <;> try ring
  | 1 =>
    set q : ℕ := n / 3
    have hn_eq : n = 3 * q + 1 := by
      have := Nat.div_add_mod n 3
      omega
    have hfn : f n = 6 * (q : ℤ) * (q : ℤ) + (9) * (q : ℤ) + (4) := by
      rw [hn_eq, f_def, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have hqpos : 0 < q := by omega
    have e_h0 : n - 1 = 3 * q + 0 := by omega
    have h0 : f (n - 1) = 6 * (q : ℤ) * (q : ℤ) + (5) * (q : ℤ) + (2) := by
      rw [e_h0, f_def, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 3 * (q - 1) + 2 := by omega
    have h1 : f (n - 2) = 6 * (q : ℤ) * (q : ℤ) + (1) * (q : ℤ) + (1) := by
      rw [e_h1, f_def, mod_add (q - 1) 2 (by decide), div_add (q - 1) 2 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h2 : n - 3 = 3 * (q - 1) + 1 := by omega
    have h2 : f (n - 3) = 6 * (q : ℤ) * (q : ℤ) + (-3) * (q : ℤ) + (1) := by
      rw [e_h2, f_def, mod_add (q - 1) 1 (by decide), div_add (q - 1) 1 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 4 = 3 * (q - 1) + 0 := by omega
    have h3 : f (n - 4) = 6 * (q : ℤ) * (q : ℤ) + (-7) * (q : ℤ) + (3) := by
      rw [e_h3, f_def, mod_add (q - 1) 0 (by decide), div_add (q - 1) 0 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h4 : n - 5 = 3 * (q - 2) + 2 := by omega
    have h4 : f (n - 5) = 6 * (q : ℤ) * (q : ℤ) + (-11) * (q : ℤ) + (6) := by
      rw [e_h4, f_def, mod_add (q - 2) 2 (by decide), div_add (q - 2) 2 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, h4, hfn] <;> try ring
  | 2 =>
    set q : ℕ := n / 3
    have hn_eq : n = 3 * q + 2 := by
      have := Nat.div_add_mod n 3
      omega
    have hfn : f n = 6 * (q : ℤ) * (q : ℤ) + (13) * (q : ℤ) + (8) := by
      rw [hn_eq, f_def, mod_add q 2 (by decide), div_add q 2 (by decide)]
      simp only [coeff] <;> try ring
    have hqpos : 0 < q := by omega
    have e_h0 : n - 1 = 3 * q + 1 := by omega
    have h0 : f (n - 1) = 6 * (q : ℤ) * (q : ℤ) + (9) * (q : ℤ) + (4) := by
      rw [e_h0, f_def, mod_add q 1 (by decide), div_add q 1 (by decide)]
      simp only [coeff] <;> try ring
    have e_h1 : n - 2 = 3 * q + 0 := by omega
    have h1 : f (n - 2) = 6 * (q : ℤ) * (q : ℤ) + (5) * (q : ℤ) + (2) := by
      rw [e_h1, f_def, mod_add q 0 (by decide), div_add q 0 (by decide)]
      simp only [coeff] <;> try ring
    have e_h2 : n - 3 = 3 * (q - 1) + 2 := by omega
    have h2 : f (n - 3) = 6 * (q : ℤ) * (q : ℤ) + (1) * (q : ℤ) + (1) := by
      rw [e_h2, f_def, mod_add (q - 1) 2 (by decide), div_add (q - 1) 2 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h3 : n - 4 = 3 * (q - 1) + 1 := by omega
    have h3 : f (n - 4) = 6 * (q : ℤ) * (q : ℤ) + (-3) * (q : ℤ) + (1) := by
      rw [e_h3, f_def, mod_add (q - 1) 1 (by decide), div_add (q - 1) 1 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    have e_h4 : n - 5 = 3 * (q - 1) + 0 := by omega
    have h4 : f (n - 5) = 6 * (q : ℤ) * (q : ℤ) + (-7) * (q : ℤ) + (3) := by
      rw [e_h4, f_def, mod_add (q - 1) 0 (by decide), div_add (q - 1) 0 (by decide)]
      simp only [coeff]
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hqcast] <;> try ring
    rw [h0, h1, h2, h3, h4, hfn] <;> try ring
  | m + 3 =>
    have hlt : n % 3 < 3 := Nat.mod_lt _ (by decide)
    omega

private theorem ogf_unfold (n : ℕ) :
    ogfA n = num.getD n 0 - ∑ i ∈ Finset.range n, den.getD (n - i) 0 * ogfA i := by
  have houter : ogfA n = ogf num den n := by
    simp [A030503.P292818388264811689.a, memo_apply, num, den]
  rw [houter, ogf_apply]
  refine congrArg (fun t => num.getD n 0 - t) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [A030503.P292818388264811689.a, memo_apply, num, den]

private theorem den_get (k : ℕ) :
    den.getD k 0 =
      if k = 0 then 1 else if k = 1 then -2 else if k = 2 then 1 else if k = 3 then -1
      else if k = 4 then 2 else if k = 5 then -1 else 0 := by
  by_cases hk : k < 6
  · interval_cases k <;> decide
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [den]; omega)]
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk2 : k ≠ 2 := by omega
    have hk3 : k ≠ 3 := by omega
    have hk4 : k ≠ 4 := by omega
    have hk5 : k ≠ 5 := by omega
    rw [if_neg hk0, if_neg hk1, if_neg hk2, if_neg hk3, if_neg hk4, if_neg hk5]
    rfl

private theorem num_zero (n : ℕ) (hn : 5 ≤ n) : num.getD n 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [num]; omega)]
  rfl

private theorem sum_den (n : ℕ) (hn : 5 ≤ n) (a : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, den.getD (n - i) 0 * a i) =
      -2 * a (n - 1) + a (n - 2) - a (n - 3) + 2 * a (n - 4) - a (n - 5) := by
  let s : Finset ℕ := {n - 1, n - 2, n - 3, n - 4, n - 5}
  have hsub : s ⊆ Finset.range n := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [Finset.mem_range]
      omega
  have hzero : ∀ x ∈ Finset.range n, x ∉ s → den.getD (n - x) 0 * a x = 0 := by
    intro x hx hnot
    have hxlt : x < n := Finset.mem_range.mp hx
    have h1 : n - x ≠ 1 := by
      intro h
      apply hnot
      have : x = n - 1 := by omega
      simp [s, this]
    have h2 : n - x ≠ 2 := by
      intro h
      apply hnot
      have : x = n - 2 := by omega
      simp [s, this]
    have h3 : n - x ≠ 3 := by
      intro h
      apply hnot
      have : x = n - 3 := by omega
      simp [s, this]
    have h4 : n - x ≠ 4 := by
      intro h
      apply hnot
      have : x = n - 4 := by omega
      simp [s, this]
    have h5 : n - x ≠ 5 := by
      intro h
      apply hnot
      have : x = n - 5 := by omega
      simp [s, this]
    have hden : den.getD (n - x) 0 = 0 := by
      rw [den_get]
      have h0 : n - x ≠ 0 := by omega
      rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    rw [hden]
    simp
  rw [(Finset.sum_subset hsub hzero).symm]
  have d1 : n - 1 ∉ ({n - 2, n - 3, n - 4, n - 5} : Finset ℕ) := by simp; omega
  have d2 : n - 2 ∉ ({n - 3, n - 4, n - 5} : Finset ℕ) := by simp; omega
  have d3 : n - 3 ∉ ({n - 4, n - 5} : Finset ℕ) := by simp; omega
  have d4 : n - 4 ∉ ({n - 5} : Finset ℕ) := by simp; omega
  simp only [s, Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_insert d3,
    Finset.sum_insert d4, Finset.sum_singleton]
  have e1 : n - (n - 1) = 1 := by omega
  have e2 : n - (n - 2) = 2 := by omega
  have e3 : n - (n - 3) = 3 := by omega
  have e4 : n - (n - 4) = 4 := by omega
  have e5 : n - (n - 5) = 5 := by omega
  rw [e1, e2, e3, e4, e5]
  have c1 : den.getD 1 0 = -2 := by decide
  have c2 : den.getD 2 0 = 1 := by decide
  have c3 : den.getD 3 0 = -1 := by decide
  have c4 : den.getD 4 0 = 2 := by decide
  have c5 : den.getD 5 0 = -1 := by decide
  rw [c1, c2, c3, c4, c5]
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

private theorem ogf_eq_f (n : ℕ) : ogfA n = f n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> simp [ogf_f_0, ogf_f_1, ogf_f_2, ogf_f_3, ogf_f_4]
    · rw [ogf_unfold, num_zero n (by omega), sum_den n (by omega) ogfA]
      rw [ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega),
        ih (n - 4) (by omega), ih (n - 5) (by omega)]
      rw [f_lin n (by omega)] <;> try ring

/-- `ogf((2+2x^2-x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
theorem A030503.P292818388264811689.correct : A030503.P292818388264811689.Spec := by
  intro n
  have hseq : A030503 (n + 3) = canon n := by
    simp [A030503, Nat.add_sub_cancel]
  rw [hseq, canon_eq_f, ogf_eq_f]

