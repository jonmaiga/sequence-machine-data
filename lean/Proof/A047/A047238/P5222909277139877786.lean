import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(xor(1, n)+1)/3]` -/
theorem A047238.P5222909277139877786.correct : A047238.P5222909277139877786.Spec := by
  show ∀ n, (P5222909277139877786.a n : ℤ) = A047238 (n + 1)
  intro n
  have heven : ∀ k : ℕ, (1 ^^^ (2 * k)) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp
    | succ i =>
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [Nat.testBit_xor]
      simp [Nat.testBit_succ, h1, h2]
  have hodd : ∀ k : ℕ, (1 ^^^ (2 * k + 1)) = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp
      omega
    | succ i =>
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [Nat.testBit_xor]
      simp [Nat.testBit_succ, h1, h2]
  have hx : ∀ j : ℕ, (1 ^^^ j) = if j % 2 = 0 then j + 1 else j - 1 := by
    intro j
    by_cases hj : j % 2 = 0
    · rw [if_pos hj]
      have hrep : j = 2 * (j / 2) := by omega
      rw [hrep]
      exact heven (j / 2)
    · rw [if_neg hj]
      have hrep : j = 2 * (j / 2) + 1 := by omega
      rw [hrep, hodd]
      omega
  have hpow_nat : 3 * n < (1 ^^^ (3 * n - n % 2)) + 1 := by
    rw [hx]
    have hmpar : (3 * n - n % 2) % 2 = 0 := by omega
    rw [if_pos hmpar]
    omega
  have hpow : (n : ℚ) < P5222909277139877786.f1 (3 * n - n % 2) := by
    show (n : ℚ) < (((1 ^^^ (3 * n - n % 2) : ℕ) : ℚ) + 1) / 3
    have hq : (3 * (n : ℚ)) < (((1 ^^^ (3 * n - n % 2) : ℕ) : ℚ) + 1) := by
      exact_mod_cast hpow_nat
    linarith
  have h_before_nat : ∀ j : ℕ, j < 3 * n - n % 2 → (1 ^^^ j) + 1 ≤ 3 * n := by
    intro j hj
    rw [hx]
    by_cases hjp : j % 2 = 0
    · rw [if_pos hjp]
      omega
    · rw [if_neg hjp]
      omega
  have h_before : ∀ j : ℕ, j < 3 * n - n % 2 → ¬ (n : ℚ) < P5222909277139877786.f1 j := by
    intro j hj hgt
    have hgt2 : (n : ℚ) < (((1 ^^^ j : ℕ) : ℚ) + 1) / 3 := hgt
    have hle_q : (((1 ^^^ j : ℕ) : ℚ) + 1) ≤ 3 * (n : ℚ) := by
      exact_mod_cast h_before_nat j hj
    linarith
  have hcount : Nat.count (fun j : ℕ => (n : ℚ) < P5222909277139877786.f1 j) (3 * n - n % 2) = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hf : Finset.filter (fun j : ℕ => (n : ℚ) < P5222909277139877786.f1 j)
        (Finset.range (3 * n - n % 2)) = ∅ := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact absurd hj.2 (h_before j hj.1)
      · intro hj
        simp at hj
    rw [hf]
    simp
  have hnth : Nat.nth (fun j : ℕ => (n : ℚ) < P5222909277139877786.f1 j) 0 = 3 * n - n % 2 := by
    have h := Nat.nth_count (p := fun j : ℕ => (n : ℚ) < P5222909277139877786.f1 j) hpow
    rw [hcount] at h
    exact h
  have ha_eq : P5222909277139877786.a n = 3 * n - n % 2 := by
    show SequenceMachineLib.nth (fun j => (n : ℚ) < P5222909277139877786.f1 j) 0 = 3 * n - n % 2
    rw [SequenceMachineLib.nth_eq]
    rw [hnth]
  rw [ha_eq]
  have hRHS : A047238 (n + 1) = 2 * ⌊(3 * (n : ℚ)) / 2⌋ := by
    simp [A047238, A047238.P14260397073045125418.a]
  rw [hRHS]
  by_cases hn : n % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    subst hk
    have hL : 3 * (2 * k) - (2 * k) % 2 = 6 * k := by omega
    rw [hL]
    have hfloor : ⌊(3 * (((2 * k : ℕ)) : ℚ)) / 2⌋ = ((3 * k : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfloor]
    push_cast
    ring
  · have hn1 : n % 2 = 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    subst hk
    have hL : 3 * (2 * k + 1) - (2 * k + 1) % 2 = 6 * k + 2 := by omega
    rw [hL]
    have hfloor : ⌊(3 * (((2 * k + 1 : ℕ)) : ℚ)) / 2⌋ = ((3 * k + 1 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfloor]
    push_cast
    ring
