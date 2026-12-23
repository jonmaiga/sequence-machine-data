import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[or(2, 4*n)/5]` -/
theorem A047207.P9242480348868511358.correct : A047207.P9242480348868511358.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 2 (4 * j) = 4 * j + 2 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * j)).testBit i = (4 * j + 2).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have h1 : (4 * j) % 2 = 0 := by omega
        have h2 : (4 * j + 2) % 2 = 0 := by omega
        have h3 : (2 : ℕ) % 2 = 0 := rfl
        simp [Nat.testBit_zero, h1, h2, h3]
    | succ i =>
        simp only [Nat.testBit_succ]
        cases i with
        | zero =>
            have h1 : (4 * j) / 2 = 2 * j := by omega
            have h2 : (4 * j + 2) / 2 = 2 * j + 1 := by omega
            have h3 : (2 : ℕ) / 2 = 1 := rfl
            rw [h1, h2, h3]
            have hm1 : (2 * j) % 2 = 0 := by omega
            have hm2 : (2 * j + 1) % 2 = 1 := by omega
            have hm3 : (1 : ℕ) % 2 = 1 := rfl
            simp [Nat.testBit_zero, hm1, hm2, hm3]
        | succ i =>
            simp only [Nat.testBit_succ]
            have h1 : ((4 * j) / 2) / 2 = j := by omega
            have h2 : ((4 * j + 2) / 2) / 2 = j := by omega
            have h3 : ((2 : ℕ) / 2) / 2 = 0 := rfl
            rw [h1, h2, h3]
            simp
  have hp0 : ∀ j : ℕ, ((n : ℚ) < P9242480348868511358.f1 j) ↔
      5 * n < Nat.lor 2 (4 * j) := by
    intro j
    simp only [P9242480348868511358.f1, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have h2 : (((5 * n : ℕ)) : ℚ) < ((Nat.lor 2 (4 * j) : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h2
    · intro h
      have h1 : (((5 * n : ℕ)) : ℚ) < ((Nat.lor 2 (4 * j) : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at h1
      linarith
  have hp : ∀ j : ℕ, ((n : ℚ) < P9242480348868511358.f1 j) ↔
      5 * n < 4 * j + 2 := by
    intro j
    rw [hp0 j, hlor j]
  have hm_p : (n : ℚ) < P9242480348868511358.f1 ((5 * n + 2) / 4) := by
    rw [hp]
    omega
  have hm_not : ∀ j : ℕ, j < (5 * n + 2) / 4 →
      ¬ ((n : ℚ) < P9242480348868511358.f1 j) := by
    intro j hj hpj
    rw [hp] at hpj
    omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ ((n : ℚ) < P9242480348868511358.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P9242480348868511358.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ ((n : ℚ) < P9242480348868511358.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ ((n : ℚ) < P9242480348868511358.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => (n : ℚ) < P9242480348868511358.f1 j)
      ((5 * n + 2) / 4) = 0 := hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => (n : ℚ) < P9242480348868511358.f1 j) 0 =
      (5 * n + 2) / 4 := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P9242480348868511358.f1 j) hm_p
    rw [hcount] at h
    exact h
  have hf4 : ∀ m : ℕ, (5 * (m + 4) + 2) / 4 = (5 * m + 2) / 4 + 5 := by
    intro m
    omega
  have hrec : ∀ k : ℕ, P5182596554560112218.a k =
      (((5 * k + 2) / 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk : k < 5
    · have hseed := SequenceMachineLib.rec_of_lt
        ([0, 1, 3, 4, 5] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show k < ([0, 1, 3, 4, 5] : List ℤ).length by exact hk)
      unfold P5182596554560112218.a
      rw [hseed]
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hk5 : 5 ≤ k := by omega
      have hstep0 := SequenceMachineLib.rec_of_le
        ([0, 1, 3, 4, 5] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show ([0, 1, 3, 4, 5] : List ℤ).length ≤ k by exact hk5)
      have hlt1 : k - 1 < k := by omega
      have hlt4 : k - 4 < k := by omega
      have hlt5 : k - 5 < k := by omega
      have hstep : P5182596554560112218.a k =
          P5182596554560112218.a (k - 1) +
          P5182596554560112218.a (k - 4) -
          P5182596554560112218.a (k - 5) := by
        unfold P5182596554560112218.a
        rw [hstep0]
        simp [hlt1, hlt4, hlt5]
      rw [hstep, ih (k - 1) hlt1, ih (k - 4) hlt4, ih (k - 5) hlt5]
      have e1 : (5 * k + 2) / 4 = (5 * (k - 4) + 2) / 4 + 5 := by
        have h := hf4 (k - 4)
        rw [show k - 4 + 4 = k by omega] at h
        exact h
      have e2 : (5 * (k - 1) + 2) / 4 = (5 * (k - 5) + 2) / 4 + 5 := by
        have h := hf4 (k - 5)
        rw [show k - 5 + 4 = k - 1 by omega] at h
        exact h
      omega
  simp only [P9242480348868511358.a, A047207,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [SequenceMachineLib.nth_eq, hnth]
  exact (hrec n).symm
