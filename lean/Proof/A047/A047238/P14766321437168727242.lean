import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(or(1, n)+1)/3]` -/
theorem A047238.P14766321437168727242.correct : A047238.P14766321437168727242.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 1 j = 2 * (j / 2) + 1 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| j).testBit i = (2 * (j / 2) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hmod : (2 * (j / 2) + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, hmod]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hdiv : (2 * (j / 2) + 1) / 2 = j / 2 := by omega
        rw [hdiv]
        simp
  have hp0 : ∀ j : ℕ, ((n : ℚ) < P14766321437168727242.f1 j) ↔
      3 * n < Nat.lor 1 j + 1 := by
    intro j
    simp only [P14766321437168727242.f1, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have h2 : (((3 * n : ℕ)) : ℚ) < ((Nat.lor 1 j + 1 : ℕ) : ℚ) := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h2
    · intro h
      have h1 : (((3 * n : ℕ)) : ℚ) < ((Nat.lor 1 j + 1 : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at h1
      push_cast
      linarith
  have hp : ∀ j : ℕ, ((n : ℚ) < P14766321437168727242.f1 j) ↔
      3 * n < 2 * (j / 2) + 2 := by
    intro j
    rw [hp0 j, hlor j]
  have hm_p : (n : ℚ) < P14766321437168727242.f1 (3 * n - n % 2) := by
    rw [hp]
    omega
  have hm_not : ∀ j : ℕ, j < 3 * n - n % 2 →
      ¬ ((n : ℚ) < P14766321437168727242.f1 j) := by
    intro j hj hpj
    rw [hp] at hpj
    omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ ((n : ℚ) < P14766321437168727242.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P14766321437168727242.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ ((n : ℚ) < P14766321437168727242.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ ((n : ℚ) < P14766321437168727242.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => (n : ℚ) < P14766321437168727242.f1 j)
      (3 * n - n % 2) = 0 := hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => (n : ℚ) < P14766321437168727242.f1 j) 0 =
      3 * n - n % 2 := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P14766321437168727242.f1 j) hm_p
    rw [hcount] at h
    exact h
  simp only [P14766321437168727242.a, A047238,
    P14260397073045125418.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [SequenceMachineLib.nth_eq, hnth]
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd n
  · have hn2 : n = 2 * k := by omega
    have hfloor : ⌊(3 * n : ℚ) / 2⌋ = 3 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      have hnQ : (n : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hn2
      rw [hnQ]
      push_cast
      constructor <;> linarith
    have hmod : n % 2 = 0 := by omega
    rw [hfloor]
    omega
  · have hn2 : n = 2 * k + 1 := hk
    have hfloor : ⌊(3 * n : ℚ) / 2⌋ = 3 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      have hnQ : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast hn2
      rw [hnQ]
      push_cast
      constructor <;> linarith
    have hmod : n % 2 = 1 := by omega
    rw [hfloor]
    omega
