import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[xor(1, n)/5]/2` -/
theorem A047218.P4438185054823316882.correct : A047218.P4438185054823316882.Spec := by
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
  have hxor : ∀ j : ℕ, (1 ^^^ j) + 2 * (j % 2) = j + 1 := by
    intro j
    rw [hx j]
    by_cases hj : j % 2 = 0
    · rw [if_pos hj]
      omega
    · rw [if_neg hj]
      omega
  set m := 5 * n + n % 2 with hm
  have hm_mod : m % 2 = 0 := by omega
  have hf1 : ∀ j : ℕ, P4438185054823316882.f1 j = (((1 ^^^ j : ℕ) : ℚ) / 5) := by
    intro j
    have h : Nat.xor 1 j = 1 ^^^ j := rfl
    show ((Nat.xor 1 j : ℕ) : ℚ) / 5 = (((1 ^^^ j : ℕ) : ℚ) / 5)
    rw [h]
  have hxm : (1 ^^^ m) = m + 1 := by
    have hx2 := hxor m
    omega
  have hpm : (n : ℚ) < P4438185054823316882.f1 m := by
    rw [hf1 m, hxm]
    have hmn : 5 * n ≤ m := by omega
    have hcast : (5 : ℚ) * (n : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmn
    push_cast
    linarith
  have hbefore : ∀ j : ℕ, j < m → ¬ (n : ℚ) < P4438185054823316882.f1 j := by
    intro j hj
    rw [hf1 j]
    have hxj := hxor j
    have hle : (1 ^^^ j) ≤ 5 * n := by omega
    have hcast : (((1 ^^^ j) : ℕ) : ℚ) ≤ 5 * (n : ℚ) := by exact_mod_cast hle
    linarith
  have hcount : Nat.count (fun j : ℕ => (n : ℚ) < P4438185054823316882.f1 j) m = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hf : Finset.filter (fun j : ℕ => (n : ℚ) < P4438185054823316882.f1 j) (Finset.range m) = ∅ := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact absurd hj.2 (hbefore j hj.1)
      · intro hj
        simp at hj
    rw [hf]
    simp
  have hnth : Nat.nth (fun j : ℕ => (n : ℚ) < P4438185054823316882.f1 j) 0 = m := by
    have h := Nat.nth_count (p := fun j : ℕ => (n : ℚ) < P4438185054823316882.f1 j) hpm
    rw [hcount] at h
    exact h
  have ha : P4438185054823316882.a n = (m : ℚ) / 2 := by
    show (SequenceMachineLib.nth (fun j => (n : ℚ) < P4438185054823316882.f1 j) 0 : ℚ) / 2 = (m : ℚ) / 2
    rw [SequenceMachineLib.nth_eq, hnth]
  have hRHS : A047218 (n + 1) = ⌊5 * ((n : ℚ) + 1) / 2⌋ - 2 := by
    simp [A047218, P12362791311827323868.a]
  rw [ha, hRHS]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn2 : n = 2 * k := by omega
    have hm_nat : m = 10 * k := by omega
    have hfloor : ⌊5 * ((n : ℚ) + 1) / 2⌋ = 5 * (k : ℤ) + 2 := by
      rw [Int.floor_eq_iff, hn2]
      push_cast
      constructor <;> linarith
    rw [hfloor, hm_nat]
    push_cast
    ring
  · have hm_nat : m = 10 * k + 6 := by omega
    have hfloor : ⌊5 * ((n : ℚ) + 1) / 2⌋ = 5 * (k : ℤ) + 5 := by
      rw [Int.floor_eq_iff, hk]
      push_cast
      constructor <;> linarith
    rw [hfloor, hm_nat]
    push_cast
    ring
