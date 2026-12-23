import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(1, n)/4+n)` -/
theorem A047201.P9175744339272432181.correct : A047201.P9175744339272432181.Spec := by
  intro n
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k + 1)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1]
        simp
  have hlor_bounds_odd : n ≤ Nat.lor 1 n ∧ Nat.lor 1 n ≤ n + 1 ∧ ∃ t, Nat.lor 1 n = 2 * t + 1 := by
    by_cases hev : n % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      subst hk
      rw [hlor_even k]
      exact ⟨by omega, by omega, ⟨k, rfl⟩⟩
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      subst hk
      rw [hlor_odd k]
      exact ⟨by omega, by omega, ⟨k, rfl⟩⟩
  obtain ⟨hlb, hub, t, ht⟩ := hlor_bounds_odd
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P9175744339272432181.a, A047201, P7922111329250007855.a,
    SequenceMachineLib.memo_apply, hn1]
  have hf_le : (⌊((n : ℚ) + 4) / 4⌋ : ℚ) ≤ ((n : ℚ) + 4) / 4 := Int.floor_le _
  have hf_lt : ((n : ℚ) + 4) / 4 < (⌊((n : ℚ) + 4) / 4⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have hq1 : (4 : ℚ) * (⌊((n : ℚ) + 4) / 4⌋ : ℚ) ≤ (n : ℚ) + 4 := by linarith
  have hq2 : (n : ℚ) + 4 < (4 : ℚ) * (⌊((n : ℚ) + 4) / 4⌋ : ℚ) + 4 := by linarith
  have h1z : 4 * ⌊((n : ℚ) + 4) / 4⌋ ≤ (n : ℤ) + 4 := by exact_mod_cast hq1
  have h2z : (n : ℤ) + 4 < 4 * ⌊((n : ℚ) + 4) / 4⌋ + 4 := by exact_mod_cast hq2
  have hlbz : (n : ℤ) ≤ (Nat.lor 1 n : ℤ) := by exact_mod_cast hlb
  have hubz : (Nat.lor 1 n : ℤ) ≤ (n : ℤ) + 1 := by exact_mod_cast hub
  have htz : (Nat.lor 1 n : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  have hlowz : 4 * ⌊((n : ℚ) + 4) / 4⌋ - 4 < (Nat.lor 1 n : ℤ) := by omega
  have hupz : (Nat.lor 1 n : ℤ) ≤ 4 * ⌊((n : ℚ) + 4) / 4⌋ := by omega
  have hlowq : (4 : ℚ) * (⌊((n : ℚ) + 4) / 4⌋ : ℚ) - 4 < (Nat.lor 1 n : ℚ) := by
    exact_mod_cast hlowz
  have hupq : (Nat.lor 1 n : ℚ) ≤ (4 : ℚ) * (⌊((n : ℚ) + 4) / 4⌋ : ℚ) := by
    exact_mod_cast hupz
  rw [Int.ceil_eq_iff]
  refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
