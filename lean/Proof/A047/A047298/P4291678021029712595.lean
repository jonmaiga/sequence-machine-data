import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, 2*n)-round(n/4)` -/
theorem A047298.P4291678021029712595.correct : A047298.P4291678021029712595.Spec := by
  intro n
  have hsucc : ∀ m j : ℕ, Nat.testBit m (j + 1) = Nat.testBit (m / 2) j := by
    intro m j
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro j
    rw [← hsucc, Nat.testBit_lor, hsucc a j, hsucc b j, Nat.testBit_lor]
  have hlor : Nat.lor 1 (2 * n) = 2 * n + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod : (2 * n) % 2 = 0 := by omega
      have hmod1 : (2 * n + 1) % 2 = 1 := by omega
      simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod, hmod1]
    | succ j =>
      have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
        rw [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ j := by positivity
        omega
      have h1 : Nat.testBit 1 (j + 1) = false := by first | exact Nat.testBit_one_succ j | simp [Nat.testBit_one] | simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      have hd1 : (2 * n) / 2 = n := by omega
      have hd2 : (2 * n + 1) / 2 = n := by omega
      simp [Nat.testBit_lor, h1, hsucc, hd1, hd2, hdiv_lor]
  have hceil_half : ∀ m : ℕ, ⌈((m : ℚ) / 2)⌉ = (((m + 1) / 2 : ℕ) : ℤ) := by
    intro m
    rw [Int.ceil_eq_iff]
    have hcast : ((((m + 1) / 2 : ℕ) : ℤ) : ℚ) = (((m + 1) / 2 : ℕ) : ℚ) := by simp only [Int.cast_natCast]
    rw [hcast]
    have h1 : m ≤ 2 * ((m + 1) / 2) := by omega
    have h2 : 2 * ((m + 1) / 2) ≤ m + 1 := by omega
    have h1q : (m : ℚ) ≤ (((2 * ((m + 1) / 2) : ℕ) : ℚ)) := by exact_mod_cast h1
    have h2q : (((2 * ((m + 1) / 2) : ℕ) : ℚ)) ≤ (((m + 1 : ℕ) : ℚ)) := by exact_mod_cast h2
    push_cast at h1q h2q
    constructor <;> linarith
  have hround : SequenceMachineLib.roundAway ((n : ℚ) / 4) = (((n + 2) / 4 : ℕ) : ℤ) := by
    unfold SequenceMachineLib.roundAway
    have hnonneg : (0 : ℚ) ≤ (n : ℚ) / 4 := by positivity
    rw [if_pos hnonneg, Int.floor_eq_iff]
    have hcast : ((((n + 2) / 4 : ℕ) : ℤ) : ℚ) = (((n + 2) / 4 : ℕ) : ℚ) := by simp only [Int.cast_natCast]
    rw [hcast]
    have h1 : 4 * ((n + 2) / 4) ≤ n + 2 := by omega
    have h2 : n + 2 < 4 * ((n + 2) / 4) + 4 := by omega
    have h1q : (((4 * ((n + 2) / 4) : ℕ) : ℚ)) ≤ (((n + 2 : ℕ) : ℚ)) := by exact_mod_cast h1
    have h2q : (((n + 2 : ℕ) : ℚ)) < (((4 * ((n + 2) / 4) + 4 : ℕ) : ℚ)) := by exact_mod_cast h2
    push_cast at h1q h2q
    constructor <;> linarith
  have hL : P4291678021029712595.a n = ((2 * n + 1 : ℕ) : ℤ) - (((n + 2) / 4 : ℕ) : ℤ) := by
    simp only [P4291678021029712595.a, SequenceMachineLib.memo_apply, hlor, hround]
  have hR : A047298 (n + 1) = (((7 * n + 5) / 4 : ℕ) : ℤ) := by
    have hk : n + 1 - 1 = n := by omega
    simp only [A047298, A047298.P550719812268701662.a, SequenceMachineLib.memo_apply, hk]
    have heq : (7 * (n : ℚ) + 2) / 2 = (((7 * n + 2 : ℕ) : ℚ)) / 2 := by push_cast; ring
    rw [heq, hceil_half]
    simp only [Int.cast_natCast]
    rw [hceil_half]
    have hnat2 : ((7 * n + 2 + 1) / 2 + 1) / 2 = (7 * n + 5) / 4 := by omega
    rw [hnat2]
  rw [hL, hR]
  have hnat_final : (7 * n + 5) / 4 + (n + 2) / 4 = 2 * n + 1 := by omega
  have hcast : (((7 * n + 5) / 4 : ℕ) : ℤ) + (((n + 2) / 4 : ℕ) : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by
    exact_mod_cast hnat_final
  omega
