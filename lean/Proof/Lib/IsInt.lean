import SequenceMachineLib
import Proof.Lib.Zpow
import Mathlib.Tactic

/-! Rational and real formulas that are integers: `IsInt x` says `x = z` for an integer `z`. The lemmas show it from
the structure of the formula:

- integers, natural numbers and numerals;
- sums, differences, products, negations, natural powers and integer powers with nonnegative exponents, finite sums
  and products, `if`;
- quotients `X / Y` (also `X * Y⁻¹`, `x * (y / z)`, `x / z * y`) of integers with `Y ∣ X`;
- real powers `b ^ (m : ℝ)` and `b ^ (m / d)` with `d ∣ m`.

The anchors of the family `isint` (scripts/lean-anchors/gen_isint.py) apply them with `repeat'`, the divisibility
side goals closed by omega, numerals, factorials and binomials (`k! ∣ m!`, `a! b! ∣ (a + b)!`, `n + 1 ∣ C(2n, n)`),
`a - 1 ∣ a ^ k - 1`, `a + b ∣ a ^ k + b ^ k` for odd k, divisors, induction on n, sums and products. -/

set_option linter.unusedSectionVars false

namespace SequenceProof

/-- `roundAway` of an integer is the integer, in any ordered field with a floor (ℚ, ℝ). -/
theorem IsInt.roundAway_cast {β : Type*} [Field β] [LinearOrder β] [IsStrictOrderedRing β] [FloorRing β] (z : ℤ) :
    SequenceMachineLib.roundAway (z : β) = z := by
  unfold SequenceMachineLib.roundAway
  split_ifs with h
  · rw [Int.floor_eq_iff]; constructor <;> linarith
  · rw [neg_eq_iff_eq_neg, Int.floor_eq_iff]; constructor <;> push_cast <;> linarith

variable {α : Type*} [Field α] [CharZero α]

/-- `x` is an integer. -/
def IsInt (x : α) : Prop := ∃ z : ℤ, x = z

theorem IsInt.intCast (z : ℤ) : IsInt (z : α) := ⟨z, rfl⟩
theorem IsInt.natCast (m : ℕ) : IsInt (m : α) := ⟨m, by simp⟩
theorem IsInt.ofNat (k : ℕ) [k.AtLeastTwo] : IsInt (OfNat.ofNat k : α) := ⟨(OfNat.ofNat k : ℤ), by simp⟩
theorem IsInt.zero : IsInt (0 : α) := ⟨0, by simp⟩
theorem IsInt.one : IsInt (1 : α) := ⟨1, by simp⟩
theorem IsInt.add {x y : α} : IsInt x → IsInt y → IsInt (x + y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb]; push_cast; ring⟩
theorem IsInt.sub {x y : α} : IsInt x → IsInt y → IsInt (x - y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a - b, by rw [ha, hb]; push_cast; ring⟩
theorem IsInt.mul {x y : α} : IsInt x → IsInt y → IsInt (x * y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a * b, by rw [ha, hb]; push_cast; ring⟩
theorem IsInt.neg {x : α} : IsInt x → IsInt (-x)
  | ⟨a, ha⟩ => ⟨-a, by rw [ha]; push_cast; ring⟩
theorem IsInt.pow {x : α} (k : ℕ) : IsInt x → IsInt (x ^ k)
  | ⟨a, ha⟩ => ⟨a ^ k, by rw [ha]; push_cast; ring⟩
theorem IsInt.zpow {x : α} (e : ℤ) (he : 0 ≤ e) : IsInt x → IsInt (x ^ e)
  | ⟨a, ha⟩ => by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
    exact ⟨a ^ m, by rw [ha, zpow_natCast]; push_cast; ring⟩
theorem IsInt.sum {ι : Type*} (s : Finset ι) (f : ι → α) (h : ∀ i ∈ s, IsInt (f i)) : IsInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem IsInt.prod {ι : Type*} (s : Finset ι) (f : ι → α) (h : ∀ i ∈ s, IsInt (f i)) : IsInt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- A quotient of integers `X / Y` with `Y ∣ X` (also `Y = 0`, where it is 0). -/
theorem IsInt.div {x y : α} (X Y : ℤ) (hx : x = X) (hy : y = Y) (h : Y ∣ X) : IsInt (x / y) := by
  obtain ⟨c, rfl⟩ := h
  subst hx hy
  by_cases hY : (Y : α) = 0
  · exact ⟨0, by simp [hY]⟩
  · exact ⟨c, by push_cast; field_simp⟩
theorem IsInt.mul_inv {x y : α} (X Y : ℤ) (hx : x = X) (hy : y = Y) (h : Y ∣ X) : IsInt (x * y⁻¹) := by
  rw [← div_eq_mul_inv]; exact IsInt.div X Y hx hy h
theorem IsInt.inv_mul {x y : α} (X Y : ℤ) (hx : x = X) (hy : y = Y) (h : Y ∣ X) : IsInt (y⁻¹ * x) := by
  rw [mul_comm, ← div_eq_mul_inv]; exact IsInt.div X Y hx hy h
/-- `x * (y / z)` with `z ∣ x * y`. -/
theorem IsInt.mul_div {x y z : α} (X Y Z : ℤ) (hx : x = X) (hy : y = Y) (hz : z = Z) (h : Z ∣ X * Y) :
    IsInt (x * (y / z)) := by
  rw [← mul_div_assoc]; exact IsInt.div (X * Y) Z (by rw [hx, hy]; push_cast; ring) hz h
/-- `x / z * y` with `z ∣ x * y`. -/
theorem IsInt.div_mul {x y z : α} (X Y Z : ℤ) (hx : x = X) (hy : y = Y) (hz : z = Z) (h : Z ∣ X * Y) :
    IsInt (x / z * y) := by
  rw [div_mul_eq_mul_div]; exact IsInt.div (X * Y) Z (by rw [hx, hy]; push_cast; ring) hz h
/-- A value that its floor equals, as computed by `norm_num` for small n. -/
theorem IsInt.of_floor {β : Type*} [Field β] [LinearOrder β] [IsStrictOrderedRing β] [FloorRing β] {x : β}
    (h : ((⌊x⌋ : ℤ) : β) = x) : ∃ z : ℤ, x = z := ⟨⌊x⌋, h.symm⟩
theorem IsInt.ite {x y : α} (c : Prop) [Decidable c] (hx : IsInt x) (hy : IsInt y) : IsInt (if c then x else y) := by
  split_ifs <;> assumption
theorem IsInt.rpow_natCast {b : ℝ} (m : ℕ) (hb : IsInt b) : IsInt (b ^ (m : ℝ)) := by
  rw [Real.rpow_natCast]; exact hb.pow m
theorem IsInt.rpow_div {b : ℝ} (n d : ℕ) (h : d ∣ n) (hb : IsInt b) : IsInt (b ^ ((n : ℝ) / (d : ℝ))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, div_zero, Real.rpow_zero]; exact IsInt.one
  · rw [← Nat.cast_div h (by positivity), Real.rpow_natCast]; exact hb.pow _

/-- The floor of a quotient by a numeral is integer division. -/
theorem IsInt.floor_div_ofNat {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [FloorRing k] (a : k)
    (d : ℕ) [d.AtLeastTwo] : ⌊a / (ofNat(d) : k)⌋ = ⌊a⌋ / (ofNat(d) : ℤ) :=
  Int.floor_div_natCast a d
theorem IsInt.dvd_pow_sub_one_of {a d : ℤ} (k : ℕ) (h : a - 1 = d) : d ∣ a ^ k - 1 := by
  have := sub_dvd_pow_sub_pow a 1 k
  rwa [one_pow, h] at this
theorem IsInt.dvd_pow_sub_one_of' {a d : ℤ} (k : ℕ) (h : a - 1 = d) : d ∣ -1 + a ^ k := by
  rw [neg_add_eq_sub]; exact IsInt.dvd_pow_sub_one_of k h

end SequenceProof
