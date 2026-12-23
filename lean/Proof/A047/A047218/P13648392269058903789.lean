import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[xor(1, 2*n)/5]` -/
theorem A047218.P13648392269058903789.correct : A047218.P13648392269058903789.Spec := by
  intro n
  have hxor : ∀ j : ℕ, Nat.xor 1 (2 * j) = 2 * j + 1 := by
    intro j
    show (1 ^^^ (2 * j)) = 2 * j + 1
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have he : ¬ Odd (2 * j) := by
        intro hodd
        obtain ⟨k, hk⟩ := hodd
        omega
      have ho : Odd (2 * j + 1) := ⟨j, by ring⟩
      have hm1 : (2 * j) % 2 = 0 := by omega
      have hm2 : (2 * j + 1) % 2 = 1 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, he, ho, hm1, hm2]
    | succ i =>
      have h_one : (1 : ℕ).testBit (Nat.succ i) = false := by
        simp [Nat.testBit_succ]
      have h_even : (2 * j).testBit (Nat.succ i) = j.testBit i := by
        rw [Nat.testBit_succ]
        have hdiv : 2 * j / 2 = j := by omega
        rw [hdiv]
      have h_odd : (2 * j + 1).testBit (Nat.succ i) = j.testBit i := by
        rw [Nat.testBit_succ]
        have hdiv : (2 * j + 1) / 2 = j := by omega
        rw [hdiv]
      simp [Nat.testBit_xor, h_one, h_even, h_odd]
  have hiff : ∀ j : ℕ, ((n : ℚ) < P13648392269058903789.f1 j) ↔ 5 * n < 2 * j + 1 := by
    intro j
    show ((n : ℚ) < ((Nat.xor 1 (2 * j) : ℚ) / 5)) ↔ 5 * n < 2 * j + 1
    rw [hxor j]
    constructor
    · intro h
      push_cast at h
      have hq : ((5 * n : ℕ) : ℚ) < ((2 * j + 1 : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    · intro h
      have hq : ((5 * n : ℕ) : ℚ) < ((2 * j + 1 : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at hq
      push_cast
      linarith
  have hp : (n : ℚ) < P13648392269058903789.f1 (5 * (n + 1) / 2 - 2) := by
    rw [hiff]
    omega
  have hcount : Nat.count (fun j : ℕ => (n : ℚ) < P13648392269058903789.f1 j)
      (5 * (n + 1) / 2 - 2) = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hf : Finset.filter (fun j : ℕ => (n : ℚ) < P13648392269058903789.f1 j)
        (Finset.range (5 * (n + 1) / 2 - 2)) = ∅ := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact absurd ((hiff j).mp hj.2) (by omega)
      · intro hj
        simp at hj
    rw [hf]
    simp
  have hnth : Nat.nth (fun j : ℕ => (n : ℚ) < P13648392269058903789.f1 j) 0 =
      5 * (n + 1) / 2 - 2 := by
    have h := Nat.nth_count (p := fun j : ℕ => (n : ℚ) < P13648392269058903789.f1 j) hp
    rw [hcount] at h
    exact h
  have ha_eq : P13648392269058903789.a n = 5 * (n + 1) / 2 - 2 := by
    show SequenceMachineLib.nth (fun j => (n : ℚ) < P13648392269058903789.f1 j) 0 =
      5 * (n + 1) / 2 - 2
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  have hA : A047218 (n + 1) = ⌊(5 * ((n : ℚ) + 1)) / 2⌋ - 2 := rfl
  show ((P13648392269058903789.a n : ℕ) : ℤ) = A047218 (n + 1)
  rw [ha_eq, hA]
  have hcast : (5 * ((n : ℚ) + 1)) = ((5 * (n + 1) : ℕ) : ℚ) := by
    push_cast
    ring
  rw [hcast]
  have hfloor : ⌊((5 * (n + 1) : ℕ) : ℚ) / 2⌋ = ((5 * (n + 1) / 2 : ℕ) : ℤ) := by
    set k := 5 * (n + 1) / 2 with hk
    set m := 5 * (n + 1) with hm
    have h1 : 2 * k ≤ m := by omega
    have h2 : m < 2 * k + 2 := by omega
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have h1q : ((2 * k : ℕ) : ℚ) ≤ ((m : ℕ) : ℚ) := by exact_mod_cast h1
    have h2q : ((m : ℕ) : ℚ) < ((2 * k + 2 : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at h1q h2q
    constructor <;> linarith
  rw [hfloor]
  have hK2 : 2 ≤ 5 * (n + 1) / 2 := by omega
  omega
