import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(1, 7*n)/6)` -/
theorem A047304.P17010366532502764942.correct : A047304.P17010366532502764942.Spec := by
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
  by_cases hpar : n % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    subst hk
    have hn1 : 2 * k + 1 - 1 = 2 * k := by omega
    have hlor : Nat.lor 1 (7 * (2 * k)) = 14 * k + 1 := by
      have h7 : 7 * (2 * k) = 2 * (7 * k) := by ring
      rw [h7, hlor_even (7 * k)]
      ring
    simp only [P17010366532502764942.a, A047304, P14150596688592635380.a,
      SequenceMachineLib.memo_apply, hn1]
    rw [hlor]
    set t := ⌊(((2 * k : ℕ) : ℚ) + 6) / 6⌋ with ht_def
    have ht1 : 6 * t ≤ 2 * (k : ℤ) + 6 := by
      have h := Int.floor_le ((((2 * k : ℕ) : ℚ) + 6) / 6)
      rw [← ht_def] at h
      have h2 : ((6 * t : ℤ) : ℚ) ≤ 2 * (k : ℚ) + 6 := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h2
    have ht2 : 2 * (k : ℤ) + 6 < 6 * (t + 1) := by
      have h := Int.lt_floor_add_one ((((2 * k : ℕ) : ℚ) + 6) / 6)
      rw [← ht_def] at h
      have h2 : 2 * (k : ℚ) + 6 < ((6 * (t + 1) : ℤ) : ℚ) := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h2
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · have hint : 6 * (2 * (k : ℤ) + t - 1) < 14 * (k : ℤ) + 1 := by omega
      have hQ : ((6 * (2 * (k : ℤ) + t - 1) : ℤ) : ℚ) < ((14 * (k : ℤ) + 1 : ℤ) : ℚ) := by
        exact_mod_cast hint
      push_cast at hQ ⊢
      linarith
    · have hint : 14 * (k : ℤ) + 1 ≤ 6 * (2 * (k : ℤ) + t) := by omega
      have hQ : ((14 * (k : ℤ) + 1 : ℤ) : ℚ) ≤ ((6 * (2 * (k : ℤ) + t) : ℤ) : ℚ) := by
        exact_mod_cast hint
      push_cast at hQ ⊢
      linarith
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    subst hk
    have hn1 : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
    have hlor : Nat.lor 1 (7 * (2 * k + 1)) = 14 * k + 7 := by
      have h7 : 7 * (2 * k + 1) = 2 * (7 * k + 3) + 1 := by ring
      rw [h7, hlor_odd (7 * k + 3)]
      ring
    simp only [P17010366532502764942.a, A047304, P14150596688592635380.a,
      SequenceMachineLib.memo_apply, hn1]
    rw [hlor]
    set t := ⌊(((2 * k + 1 : ℕ) : ℚ) + 6) / 6⌋ with ht_def
    have ht1 : 6 * t ≤ 2 * (k : ℤ) + 1 + 6 := by
      have h := Int.floor_le ((((2 * k + 1 : ℕ) : ℚ) + 6) / 6)
      rw [← ht_def] at h
      have h2 : ((6 * t : ℤ) : ℚ) ≤ 2 * (k : ℚ) + 1 + 6 := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h2
    have ht2 : 2 * (k : ℤ) + 1 + 6 < 6 * (t + 1) := by
      have h := Int.lt_floor_add_one ((((2 * k + 1 : ℕ) : ℚ) + 6) / 6)
      rw [← ht_def] at h
      have h2 : 2 * (k : ℚ) + 1 + 6 < ((6 * (t + 1) : ℤ) : ℚ) := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h2
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · have hint : 6 * (2 * (k : ℤ) + 1 + t - 1) < 14 * (k : ℤ) + 7 := by omega
      have hQ : ((6 * (2 * (k : ℤ) + 1 + t - 1) : ℤ) : ℚ) < ((14 * (k : ℤ) + 7 : ℤ) : ℚ) := by
        exact_mod_cast hint
      push_cast at hQ ⊢
      linarith
    · have hint : 14 * (k : ℤ) + 7 ≤ 6 * (2 * (k : ℤ) + 1 + t) := by omega
      have hQ : ((14 * (k : ℤ) + 7 : ℤ) : ℚ) ≤ ((6 * (2 * (k : ℤ) + 1 + t) : ℤ) : ℚ) := by
        exact_mod_cast hint
      push_cast at hQ ⊢
      linarith
