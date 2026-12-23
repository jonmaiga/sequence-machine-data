import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(1, n)/6+n)` -/
theorem A047304.P11871826775825102792.correct : A047304.P11871826775825102792.Spec := by
  intro n
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_even : ∀ k, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have d1 : (2 * k) / 2 = k := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_lor, Nat.testBit_succ, d1, d2, hdiv_lor]
  have hlor_odd : ∀ k, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have d2 : (2 * k + 1) / 2 = k := by omega
      have d1 : (1 ||| (2 * k + 1)) / 2 = k := by
        rw [hdiv_lor, d2]
        simp
      simp [Nat.testBit_lor, Nat.testBit_succ, d1, d2, hdiv_lor]
  have hfloor_gen : ∀ m q r : ℕ, m = 6 * q + r → r < 6 →
      ⌊((m : ℚ) + 6) / 6⌋ = (q : ℤ) + 1 := by
    intro m q r hm hr
    have hmQ : (m : ℚ) = 6 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hm
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
    have hr5 : (r : ℚ) ≤ 5 := by
      have hr5n : r ≤ 5 := by omega
      exact_mod_cast hr5n
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  simp only [P11871826775825102792.a, A047304, A047304.P14150596688592635380.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [hlor_even k]
    obtain ⟨q, r, hr, hn⟩ : ∃ q r, r < 6 ∧ 2 * k = 6 * q + r :=
      ⟨(2 * k) / 6, (2 * k) % 6, Nat.mod_lt _ (by norm_num), by omega⟩
    have hmQ : 2 * (k : ℚ) = 6 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
    have hr5 : (r : ℚ) ≤ 5 := by
      have hr5n : r ≤ 5 := by omega
      exact_mod_cast hr5n
    rw [hfloor_gen (2 * k) q r hn hr, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  · rw [hlor_odd k]
    obtain ⟨q, r, hr, hn⟩ : ∃ q r, r < 6 ∧ 2 * k + 1 = 6 * q + r :=
      ⟨(2 * k + 1) / 6, (2 * k + 1) % 6, Nat.mod_lt _ (by norm_num), by omega⟩
    have hmQ : 2 * (k : ℚ) + 1 = 6 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn
    have hrposn : 0 < r := by omega
    have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrposn
    have hr5 : (r : ℚ) ≤ 5 := by
      have hr5n : r ≤ 5 := by omega
      exact_mod_cast hr5n
    rw [hfloor_gen (2 * k + 1) q r hn hr, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
