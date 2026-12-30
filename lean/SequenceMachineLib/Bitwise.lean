import Mathlib.Data.Int.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
# SequenceMachineLib.Bitwise

Bitwise operations with a constant, as arithmetic. For the tactics `bitwise_constants*`: `Nat.land`, `Nat.lor`,
`Nat.xor`, `Int.land`, `Int.lor` and `Int.xor` with a numeral as one argument are written with `%`, `/` and `if`,
which `omega`, `ring` and `linarith` understand:

* `lor a c = a + c - land a c` and `xor a c = a + c - 2 * land a c`,
* `land a c = (if a % 2 = 1 then c % 2 else 0) + 2 * land (a / 2) (c / 2)`, down to `land a 0 = 0`,
* for a negative constant of `ℤ`, `land a c = a - land a (-c - 1)`, and `land a (-1) = a`.

The lemmas with a hypothesis on the constant (`0 < c`, `c ≠ 0 ∧ c ≠ -1`, `c < -1`) are for
`simp (disch := decide)`: `decide` proves the hypothesis for a numeral only, so an operation without a constant
stays as it is, and the rewriting stops at `0` and `-1`. No lemma has a `simp` attribute.
-/

namespace SequenceMachineLib.Bits

/-! ## One bit at a time, any arguments -/

theorem nat_land_step (a b : ℕ) : Nat.land a b = 2 * Nat.land (a / 2) (b / 2) + a % 2 * (b % 2) := by
  show a &&& b = 2 * ((a / 2) &&& (b / 2)) + a % 2 * (b % 2)
  have h1 := Nat.and_div_two (a := a) (b := b)
  have h2 := Nat.and_mod_two_pow (a := a) (b := b) (n := 1)
  have h3 : (a % 2) &&& (b % 2) = a % 2 * (b % 2) := by
    have ha := Nat.mod_lt a (by norm_num : 0 < 2)
    have hb := Nat.mod_lt b (by norm_num : 0 < 2)
    generalize a % 2 = x at *
    generalize b % 2 = y at *
    interval_cases x <;> interval_cases y <;> rfl
  rw [← h1, ← h3]
  simp only [pow_one] at h2
  omega

theorem nat_lor_step (a b : ℕ) :
    Nat.lor a b = 2 * Nat.lor (a / 2) (b / 2) + (a % 2 + b % 2 - a % 2 * (b % 2)) := by
  show a ||| b = 2 * ((a / 2) ||| (b / 2)) + (a % 2 + b % 2 - a % 2 * (b % 2))
  have h1 := Nat.or_div_two (a := a) (b := b)
  have h2 := Nat.or_mod_two_pow (a := a) (b := b) (n := 1)
  have h3 : (a % 2) ||| (b % 2) = a % 2 + b % 2 - a % 2 * (b % 2) := by
    have ha := Nat.mod_lt a (by norm_num : 0 < 2)
    have hb := Nat.mod_lt b (by norm_num : 0 < 2)
    generalize a % 2 = x at *
    generalize b % 2 = y at *
    interval_cases x <;> interval_cases y <;> rfl
  rw [← h1, ← h3]
  simp only [pow_one] at h2
  omega

theorem nat_xor_step (a b : ℕ) :
    Nat.xor a b = 2 * Nat.xor (a / 2) (b / 2) + (a % 2 + b % 2 - 2 * (a % 2 * (b % 2))) := by
  show a ^^^ b = 2 * ((a / 2) ^^^ (b / 2)) + (a % 2 + b % 2 - 2 * (a % 2 * (b % 2)))
  have h1 := Nat.xor_div_two (a := a) (b := b)
  have h2 := Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
  have h3 : (a % 2) ^^^ (b % 2) = a % 2 + b % 2 - 2 * (a % 2 * (b % 2)) := by
    have ha := Nat.mod_lt a (by norm_num : 0 < 2)
    have hb := Nat.mod_lt b (by norm_num : 0 < 2)
    generalize a % 2 = x at *
    generalize b % 2 = y at *
    interval_cases x <;> interval_cases y <;> rfl
  rw [← h1, ← h3]
  simp only [pow_one] at h2
  omega

/-- The lowest bit of an integer, as `Int.bodd` and as a remainder. -/
theorem int_bodd_emod (a : ℤ) : (a.bodd = true ∧ a % 2 = 1) ∨ (a.bodd = false ∧ a % 2 = 0) := by
  have ha := Int.bodd_add_div2 a
  rw [Int.div2_val] at ha
  rcases Bool.eq_false_or_eq_true a.bodd with h | h <;>
    simp only [h, Bool.cond_true, Bool.cond_false] at ha <;> [left; right] <;> exact ⟨h, by omega⟩

theorem int_land_step (a b : ℤ) : Int.land a b = 2 * Int.land (a / 2) (b / 2) + a % 2 * (b % 2) := by
  conv_lhs => rw [← Int.bit_decomp a, ← Int.bit_decomp b, Int.land_bit]
  rw [Int.bit_val, Int.div2_val, Int.div2_val]
  rcases int_bodd_emod a with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases int_bodd_emod b with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    rw [h1, h2, e1, e2] <;> simp

theorem int_lor_step (a b : ℤ) :
    Int.lor a b = 2 * Int.lor (a / 2) (b / 2) + (a % 2 + b % 2 - a % 2 * (b % 2)) := by
  conv_lhs => rw [← Int.bit_decomp a, ← Int.bit_decomp b, Int.lor_bit]
  rw [Int.bit_val, Int.div2_val, Int.div2_val]
  rcases int_bodd_emod a with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases int_bodd_emod b with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    rw [h1, h2, e1, e2] <;> simp

theorem int_xor_step (a b : ℤ) :
    Int.xor a b = 2 * Int.xor (a / 2) (b / 2) + (a % 2 + b % 2 - 2 * (a % 2 * (b % 2))) := by
  conv_lhs => rw [← Int.bit_decomp a, ← Int.bit_decomp b, Int.lxor_bit]
  rw [Int.bit_val, Int.div2_val, Int.div2_val]
  rcases int_bodd_emod a with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases int_bodd_emod b with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    rw [h1, h2, e1, e2] <;> simp

/-! ## The constants where the rewriting stops: `0`, and `-1` in `ℤ` -/

theorem nat_land_zero (a : ℕ) : Nat.land a 0 = 0 := Nat.and_zero a

theorem nat_zero_land (a : ℕ) : Nat.land 0 a = 0 := Nat.zero_and a

theorem nat_lor_zero (a : ℕ) : Nat.lor a 0 = a := Nat.or_zero a

theorem nat_zero_lor (a : ℕ) : Nat.lor 0 a = a := Nat.zero_or a

theorem nat_xor_zero (a : ℕ) : Nat.xor a 0 = a := Nat.xor_zero a

theorem nat_zero_xor (a : ℕ) : Nat.xor 0 a = a := Nat.zero_xor a

theorem int_land_zero (a : ℤ) : Int.land a 0 = 0 := by
  cases a <;> simp [Int.land, Nat.ldiff]

theorem int_zero_land (a : ℤ) : Int.land 0 a = 0 := by
  cases a <;> simp [Int.land, Nat.ldiff]

theorem int_zero_lor (a : ℤ) : Int.lor 0 a = a := by
  cases a <;> simp [Int.lor, Nat.ldiff]

theorem int_zero_xor (a : ℤ) : Int.xor 0 a = a := by
  cases a <;> simp [Int.xor]

theorem int_land_neg_one (a : ℤ) : Int.land a (-1) = a := by
  rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
  cases a with
  | ofNat m => exact congrArg Int.ofNat (by simp [Nat.ldiff])
  | negSucc m => exact congrArg Int.negSucc (Nat.or_zero m)

theorem int_neg_one_land (a : ℤ) : Int.land (-1) a = a := by
  rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
  cases a with
  | ofNat m => exact congrArg Int.ofNat (by simp [Nat.ldiff])
  | negSucc m => exact congrArg Int.negSucc (Nat.zero_or m)

theorem int_neg_one_lor (a : ℤ) : Int.lor (-1) a = -1 := by
  rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
  cases a with
  | ofNat m => exact congrArg Int.negSucc (by simp [Nat.ldiff])
  | negSucc m => exact congrArg Int.negSucc (Nat.zero_and m)

theorem int_neg_one_xor (a : ℤ) : Int.xor (-1) a = -a - 1 := by
  rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
  cases a with
  | ofNat m => show Int.negSucc (0 ^^^ m) = _; rw [Nat.zero_xor]; simp [Int.negSucc_eq]; omega
  | negSucc m => show ((0 ^^^ m : ℕ) : ℤ) = _; rw [Nat.zero_xor]; simp [Int.negSucc_eq]

/-! ## Or and xor from and, any arguments -/

theorem nat_sums (a b : ℕ) :
    Nat.lor a b + Nat.land a b = a + b ∧ Nat.xor a b + 2 * Nat.land a b = a + b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [nat_zero_lor, nat_zero_xor, nat_zero_land]
      omega
    · have h := ih (a / 2) (Nat.div_lt_self ha (by norm_num)) (b / 2)
      rw [nat_lor_step a b, nat_xor_step a b, nat_land_step a b]
      have hx := Nat.mod_lt a (show 0 < 2 by norm_num)
      rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> rw [h2] <;> omega

/-- By induction on a bound `k` of `|a|`: `a / 2` is closer to zero unless `a` is `0` or `-1`. With the complement
`-b - 1` of the other argument, and the symmetry of `Int.land`. -/
theorem int_sums (k : ℕ) (a b : ℤ) (h : a.natAbs ≤ k) :
    Int.lor a b + Int.land a b = a + b ∧ Int.xor a b + 2 * Int.land a b = a + b ∧
      Int.land a b + Int.land a (-b - 1) = a ∧ Int.land a b = Int.land b a := by
  induction k generalizing a b with
  | zero =>
    obtain rfl : a = 0 := by omega
    rw [int_zero_lor, int_zero_xor, int_zero_land, int_zero_land, int_land_zero]
    omega
  | succ k ih =>
    by_cases hm : a = -1
    · subst hm
      rw [int_neg_one_lor, int_neg_one_xor, int_neg_one_land, int_neg_one_land, int_land_neg_one]
      omega
    · by_cases hz : a = 0
      · subst hz
        rw [int_zero_lor, int_zero_xor, int_zero_land, int_zero_land, int_land_zero]
        omega
      · have h3 := ih (a / 2) (b / 2) (by omega)
        have h4 : (-b - 1) / 2 = -(b / 2) - 1 := by omega
        have h5 : (-b - 1) % 2 = 1 - b % 2 := by omega
        rw [int_lor_step a b, int_xor_step a b, int_land_step a b, int_land_step a (-b - 1), int_land_step b a,
          h4, h5]
        rcases Int.emod_two_eq_zero_or_one b with h2 | h2 <;> rw [h2] <;> omega

theorem int_land_comm (a b : ℤ) : Int.land a b = Int.land b a :=
  (int_sums _ a b le_rfl).2.2.2

theorem int_lor_zero (a : ℤ) : Int.lor a 0 = a := by
  have := (int_sums _ a 0 le_rfl).1
  rw [int_land_zero] at this
  omega

theorem int_lor_neg_one (a : ℤ) : Int.lor a (-1) = -1 := by
  have := (int_sums _ a (-1) le_rfl).1
  rw [int_land_neg_one] at this
  omega

theorem int_xor_zero (a : ℤ) : Int.xor a 0 = a := by
  have := (int_sums _ a 0 le_rfl).2.1
  rw [int_land_zero] at this
  omega

theorem int_xor_neg_one (a : ℤ) : Int.xor a (-1) = -a - 1 := by
  have := (int_sums _ a (-1) le_rfl).2.1
  rw [int_land_neg_one] at this
  omega

/-! ## A constant `c` as one argument, for `simp (disch := decide)`

`right`: the constant is the second argument, `left`: the first. Both give `land` with the constant second. -/

theorem nat_lor_right (a c : ℕ) (_ : 0 < c) : Nat.lor a c = a + (c - Nat.land a c) := by
  have := (nat_sums a c).1
  have : Nat.land a c ≤ c := Nat.and_le_right
  omega

theorem nat_lor_left (c a : ℕ) (_ : 0 < c) : Nat.lor c a = a + (c - Nat.land a c) := by
  have := (nat_sums c a).1
  have : Nat.land a c ≤ c := Nat.and_le_right
  rw [show Nat.land a c = Nat.land c a from Nat.and_comm a c] at *
  omega

theorem nat_xor_right (a c : ℕ) (_ : 0 < c) : Nat.xor a c = a + c - 2 * Nat.land a c := by
  have := (nat_sums a c).2
  omega

theorem nat_xor_left (c a : ℕ) (_ : 0 < c) : Nat.xor c a = a + c - 2 * Nat.land a c := by
  have := (nat_sums c a).2
  rw [show Nat.land a c = Nat.land c a from Nat.and_comm a c]
  omega

/-! Under a cast to `ℤ` there is no truncated subtraction: these go first, `push_cast` cannot enter the natural
ones. -/

theorem nat_lor_right_cast (a c : ℕ) (_ : 0 < c) :
    ((Nat.lor a c : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - ((Nat.land a c : ℕ) : ℤ) := by
  have := (nat_sums a c).1
  omega

theorem nat_lor_left_cast (c a : ℕ) (_ : 0 < c) :
    ((Nat.lor c a : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - ((Nat.land a c : ℕ) : ℤ) := by
  have := (nat_sums c a).1
  rw [show Nat.land a c = Nat.land c a from Nat.and_comm a c]
  omega

theorem nat_xor_right_cast (a c : ℕ) (_ : 0 < c) :
    ((Nat.xor a c : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - 2 * ((Nat.land a c : ℕ) : ℤ) := by
  have := (nat_sums a c).2
  omega

theorem nat_xor_left_cast (c a : ℕ) (_ : 0 < c) :
    ((Nat.xor c a : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - 2 * ((Nat.land a c : ℕ) : ℤ) := by
  have := (nat_sums c a).2
  rw [show Nat.land a c = Nat.land c a from Nat.and_comm a c]
  omega

theorem nat_land_right (a c : ℕ) (_ : 0 < c) :
    Nat.land a c = (if a % 2 = 1 then c % 2 else 0) + 2 * Nat.land (a / 2) (c / 2) := by
  rw [nat_land_step a c]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> simp [add_comm]

theorem nat_land_left (c a : ℕ) (_ : 0 < c) :
    Nat.land c a = (if a % 2 = 1 then c % 2 else 0) + 2 * Nat.land (a / 2) (c / 2) := by
  rw [show Nat.land c a = Nat.land a c from Nat.and_comm c a, nat_land_step a c]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> simp [add_comm]

theorem int_lor_right (a c : ℤ) (_ : c ≠ 0 ∧ c ≠ -1) : Int.lor a c = a + c - Int.land a c := by
  have := (int_sums _ a c le_rfl).1
  omega

theorem int_lor_left (c a : ℤ) (_ : c ≠ 0 ∧ c ≠ -1) : Int.lor c a = a + c - Int.land a c := by
  have := (int_sums _ c a le_rfl).1
  rw [int_land_comm a c]
  omega

theorem int_xor_right (a c : ℤ) (_ : c ≠ 0 ∧ c ≠ -1) : Int.xor a c = a + c - 2 * Int.land a c := by
  have := (int_sums _ a c le_rfl).2.1
  omega

theorem int_xor_left (c a : ℤ) (_ : c ≠ 0 ∧ c ≠ -1) : Int.xor c a = a + c - 2 * Int.land a c := by
  have := (int_sums _ c a le_rfl).2.1
  rw [int_land_comm a c]
  omega

theorem int_land_right (a c : ℤ) (_ : 0 < c) :
    Int.land a c = (if a % 2 = 1 then c % 2 else 0) + 2 * Int.land (a / 2) (c / 2) := by
  rw [int_land_step a c]
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [h] <;> simp [add_comm]

theorem int_land_left (c a : ℤ) (_ : 0 < c) :
    Int.land c a = (if a % 2 = 1 then c % 2 else 0) + 2 * Int.land (a / 2) (c / 2) := by
  rw [int_land_comm c a, int_land_step a c]
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [h] <;> simp [add_comm]

/-- A negative constant is the complement of a natural one: `-c - 1`. -/
theorem int_land_right_neg (a c : ℤ) (_ : c < -1) : Int.land a c = a - Int.land a (-c - 1) := by
  have := (int_sums _ a c le_rfl).2.2.1
  omega

theorem int_land_left_neg (c a : ℤ) (_ : c < -1) : Int.land c a = a - Int.land a (-c - 1) := by
  have := (int_sums _ a c le_rfl).2.2.1
  rw [int_land_comm c a]
  omega

/-! ## The bit that a constant tests, as a remainder

They turn the `if` of `nat_land_right` and `int_land_right` back into `a % 2`, for `omega`. -/

theorem nat_bit_ite (a : ℕ) : (if a % 2 = 1 then 1 else 0) = a % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

theorem int_bit_ite (a : ℤ) : (if a % 2 = 1 then 1 else 0) = a % 2 := by
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [h]

theorem nat_bit_ite_cast (a : ℕ) : (if a % 2 = 1 then (1 : ℤ) else 0) = ((a % 2 : ℕ) : ℤ) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

end SequenceMachineLib.Bits
