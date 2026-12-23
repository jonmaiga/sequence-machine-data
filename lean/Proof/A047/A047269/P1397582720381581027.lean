import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[xor(3, 2*n)]+n` -/
theorem A047269.P1397582720381581027.correct : A047269.P1397582720381581027.Spec := by
  show ∀ n, (P1397582720381581027.a n : ℤ) = A047269 (n + 1)
  intro n
  have hx_even : ∀ k : ℕ, (3 ^^^ (4 * k)) = 4 * k + 3 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor]
      constructor <;> omega
    | succ i =>
      cases i with
      | zero =>
        have h1 : (4 * k) / 2 = 2 * k := by omega
        have h2 : (4 * k + 3) / 2 = 2 * k + 1 := by omega
        rw [Nat.testBit_xor]
        simp [Nat.testBit_succ, h1, h2]
      | succ i =>
        have h1 : (4 * k) / 2 / 2 = k := by omega
        have h2 : (4 * k + 3) / 2 / 2 = k := by omega
        rw [Nat.testBit_xor]
        simp [Nat.testBit_succ, h1, h2]
  have hx_odd : ∀ k : ℕ, (3 ^^^ (4 * k + 2)) = 4 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor]
      constructor <;> omega
    | succ i =>
      cases i with
      | zero =>
        have h1 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
        have h2 : (4 * k + 1) / 2 = 2 * k := by omega
        rw [Nat.testBit_xor]
        simp [Nat.testBit_succ, h1, h2]
      | succ i =>
        have h1 : (4 * k + 2) / 2 / 2 = k := by omega
        have h2 : (4 * k + 1) / 2 / 2 = k := by omega
        have h3 : (4 * k / 2 + 1) / 2 = k := by omega
        rw [Nat.testBit_xor]
        simp [Nat.testBit_succ, h1, h2, h3]
  have hf_even : ∀ k : ℕ, P1397582720381581027.f1 (2 * k) = 4 * k + 3 := by
    intro k
    show (3 ^^^ (2 * (2 * k))) = 4 * k + 3
    have h : 2 * (2 * k) = 4 * k := by ring
    rw [h]
    exact hx_even k
  have hf_odd : ∀ k : ℕ, P1397582720381581027.f1 (2 * k + 1) = 4 * k + 1 := by
    intro k
    show (3 ^^^ (2 * (2 * k + 1))) = 4 * k + 1
    have h : 2 * (2 * k + 1) = 4 * k + 2 := by ring
    rw [h]
    exact hx_odd k
  have hpow : n < P1397582720381581027.f1 (2 * ((n + 1) / 4)) := by
    rw [hf_even]
    omega
  have h_before : ∀ j : ℕ, j < 2 * ((n + 1) / 4) → ¬ n < P1397582720381581027.f1 j := by
    intro j hj hn
    by_cases hpar : j % 2 = 0
    · have hrep : j = 2 * (j / 2) := by omega
      rw [hrep, hf_even] at hn
      omega
    · have hrep : j = 2 * (j / 2) + 1 := by omega
      rw [hrep, hf_odd] at hn
      omega
  have hcount : Nat.count (fun j : ℕ => n < P1397582720381581027.f1 j) (2 * ((n + 1) / 4)) = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hf : Finset.filter (fun j : ℕ => n < P1397582720381581027.f1 j) (Finset.range (2 * ((n + 1) / 4))) = ∅ := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact absurd hj.2 (h_before j hj.1)
      · intro hj
        simp at hj
    rw [hf]
    simp
  have hnth : Nat.nth (fun j : ℕ => n < P1397582720381581027.f1 j) 0 = 2 * ((n + 1) / 4) := by
    have h := Nat.nth_count (p := fun j : ℕ => n < P1397582720381581027.f1 j) hpow
    rw [hcount] at h
    exact h
  have ha_eq : P1397582720381581027.a n = 2 * ((n + 1) / 4) + n := by
    show SequenceMachineLib.nth (fun j => n < P1397582720381581027.f1 j) 0 + n = 2 * ((n + 1) / 4) + n
    rw [SequenceMachineLib.nth_eq]
    show Nat.nth (fun j : ℕ => n < P1397582720381581027.f1 j) 0 + n = 2 * ((n + 1) / 4) + n
    rw [hnth]
  have hfloor : ⌊(n + 1 : ℚ) / 4⌋ = (((n + 1) / 4 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      have h : ((n + 1) / 4) * 4 ≤ n + 1 := by omega
      exact_mod_cast h
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 4)]
      have h : n + 1 < (((n + 1) / 4) + 1) * 4 := by omega
      exact_mod_cast h
  rw [ha_eq]
  show ((2 * ((n + 1) / 4) + n : ℕ) : ℤ) = (n : ℤ) + 2 * ⌊(n + 1 : ℚ) / 4⌋
  rw [hfloor]
  push_cast
  ring
