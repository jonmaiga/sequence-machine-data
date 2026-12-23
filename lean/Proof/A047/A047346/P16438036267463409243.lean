import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(3, (n+2)²)%(n+3)]` -/
theorem A047346.P16438036267463409243.correct : A047346.P16438036267463409243.Spec := by
  have htest_lt : ∀ x i : ℕ, x < 2 ^ i → x.testBit i = false := by
    intro x i hx
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
  have hlor : ∀ X : ℕ, Nat.lor 3 X = X + (3 - X % 4) := by
    intro X
    have hX : X = 4 * (X / 4) + X % 4 := by
      have h := Nat.div_add_mod X 4
      omega
    have hr : X % 4 < 4 := Nat.mod_lt X (by norm_num)
    have hRHS : X + (3 - X % 4) = 4 * (X / 4) + 3 := by omega
    rw [hRHS]
    apply Nat.eq_of_testBit_eq
    intro i
    change ((3 ||| X).testBit i = (4 * (X / 4) + 3).testBit i)
    rw [Nat.testBit_lor]
    by_cases hi : 2 ≤ i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have hp : 0 < 2 ^ j := by positivity
      have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by
        rw [pow_add]
        ring
      have h3lt : 3 < 2 ^ (j + 2) := by
        rw [hpow]
        omega
      rw [htest_lt 3 (j + 2) h3lt]
      simp only [Bool.false_or]
      have hdiv : ∀ a : ℕ, a < 4 → (4 * (X / 4) + a) / 2 ^ (j + 2) = (X / 4) / 2 ^ j := by
        intro a ha
        rw [hpow]
        have hq : X / 4 % 2 ^ j < 2 ^ j := Nat.mod_lt _ hp
        have hdecomp : X / 4 = 2 ^ j * ((X / 4) / 2 ^ j) + (X / 4) % 2 ^ j :=
          (Nat.div_add_mod (X / 4) (2 ^ j)).symm
        have hnum : 4 * (X / 4) + a =
            (4 * ((X / 4) % 2 ^ j) + a) + (4 * 2 ^ j) * ((X / 4) / 2 ^ j) := by
          have h2 : 4 * (X / 4) =
              4 * (2 ^ j * ((X / 4) / 2 ^ j) + (X / 4) % 2 ^ j) := by rw [← hdecomp]
          rw [h2]
          ring
        have hp4 : 0 < 4 * 2 ^ j := by positivity
        rw [hnum, Nat.add_mul_div_left _ _ hp4]
        have hlt : 4 * ((X / 4) % 2 ^ j) + a < 4 * 2 ^ j := by omega
        rw [Nat.div_eq_of_lt hlt, zero_add]
      have hdivX : X / 2 ^ (j + 2) = (X / 4) / 2 ^ j := by
        conv_lhs => rw [hX]
        exact hdiv _ hr
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdivX, hdiv 3 (by norm_num)]
    · have hi2 : i < 2 := by omega
      interval_cases i
      · have h1 : (4 * (X / 4) + 3) % 2 = 1 := by omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]
      · have h1 : ((4 * (X / 4) + 3) / 2) % 2 = 1 := by omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]
  have hf0 : P16438036267463409243.f1 0 = 1 := by
    show Nat.lor 3 ((0 + 2) ^ 2) % (0 + 3) = 1
    decide
  have hf_odd : ∀ k : ℕ, P16438036267463409243.f1 (2 * k + 1) = 3 := by
    intro k
    show Nat.lor 3 ((2 * k + 1 + 2) ^ 2) % (2 * k + 1 + 3) = 3
    have hm : 2 * k + 1 + 2 = 2 * k + 3 := by ring
    rw [hm]
    have hXmod : ((2 * k + 3) ^ 2) % 4 = 1 := by
      have hform : (2 * k + 3) ^ 2 = 4 * (k * k + 3 * k + 2) + 1 := by ring
      rw [hform]
      omega
    rw [hlor ((2 * k + 3) ^ 2), hXmod]
    have hden : 2 * k + 1 + 3 = 2 * k + 4 := by ring
    have hform2 : (2 * k + 3) ^ 2 + (3 - 1) = 3 + (2 * k + 4) * (2 * k + 2) := by ring
    rw [hden, hform2, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hf_even : ∀ k : ℕ, P16438036267463409243.f1 (2 * k + 1 + 1) = 4 := by
    intro k
    show Nat.lor 3 ((2 * k + 1 + 1 + 2) ^ 2) % (2 * k + 1 + 1 + 3) = 4
    have hm : 2 * k + 1 + 1 + 2 = 2 * k + 4 := by ring
    have hden : 2 * k + 1 + 1 + 3 = 2 * k + 5 := by ring
    rw [hm, hden]
    have hXmod : ((2 * k + 4) ^ 2) % 4 = 0 := by
      have hform : (2 * k + 4) ^ 2 = 4 * ((k + 2) ^ 2) := by ring
      rw [hform]
      omega
    rw [hlor ((2 * k + 4) ^ 2), hXmod]
    have hform2 : (2 * k + 4) ^ 2 + (3 - 0) = 4 + (2 * k + 5) * (2 * k + 3) := by ring
    rw [hform2, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hA_even : ∀ k : ℕ, A047346 (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    have e : 2 * k + 1 - 1 = 2 * k := by omega
    simp only [A047346, e, P15338646507102872476.a, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hA_odd : ∀ k : ℕ, A047346 (2 * k + 2) = 7 * (k : ℤ) + 4 := by
    intro k
    have e : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    simp only [A047346, e, P15338646507102872476.a, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have ha_succ : ∀ n : ℕ, P16438036267463409243.a (n + 1) = P16438036267463409243.a n + P16438036267463409243.f1 (n + 1) := by
    intro n
    show (∑ j ∈ Finset.range (n + 1 + 1), P16438036267463409243.f1 j) = (∑ j ∈ Finset.range (n + 1), P16438036267463409243.f1 j) + P16438036267463409243.f1 (n + 1)
    rw [Finset.sum_range_succ]
  intro n
  induction n with
  | zero =>
    have ha0 : P16438036267463409243.a 0 = 1 := by
      show (∑ j ∈ Finset.range 1, P16438036267463409243.f1 j) = 1
      rw [Finset.sum_range_one, hf0]
    rw [ha0, show 0 + 1 = 2 * 0 + 1 from rfl, hA_even 0]
    norm_num
  | succ n ih =>
    rw [ha_succ n]
    push_cast
    rw [ih]
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨k, hk⟩ := hn
      have hn2 : n = 2 * k := by omega
      subst hn2
      have h1 : A047346 (2 * k + 1) = 7 * (k : ℤ) + 1 := hA_even k
      have h2 : A047346 (2 * k + 1 + 1) = 7 * (k : ℤ) + 4 := hA_odd k
      rw [h1, h2, hf_odd k]
      push_cast
      ring
    · obtain ⟨k, hk⟩ := hn
      subst hk
      have h1 : A047346 (2 * k + 1 + 1) = 7 * (k : ℤ) + 4 := hA_odd k
      have h2 : A047346 (2 * k + 1 + 1 + 1) = 7 * ((k + 1 : ℕ) : ℤ) + 1 := hA_even (k + 1)
      rw [h1, h2, hf_even k]
      push_cast
      ring
