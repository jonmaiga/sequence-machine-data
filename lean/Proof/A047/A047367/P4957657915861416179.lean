import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[((n+1)%5)%2+1]-2` -/
theorem A047367.P4957657915861416179.correct : A047367.P4957657915861416179.Spec := by
  unfold P4957657915861416179.Spec
  intro n
  have hfloor : ∀ m : ℕ, ⌊(7 * (m : ℚ) + 1) / 5⌋ = (((7 * m + 1) / 5 : ℕ) : ℤ) := by
    intro m
    apply Int.floor_eq_iff.mpr
    constructor
    · have h1 : (7 * m + 1) / 5 * 5 ≤ 7 * m + 1 := by omega
      have h1c : ((((7 * m + 1) / 5 * 5 : ℕ)) : ℚ) ≤ ((7 * m + 1 : ℕ) : ℚ) := by
        exact_mod_cast h1
      push_cast at h1c
      have h1q : (((7 * m + 1) / 5 : ℕ) : ℚ) * 5 ≤ 7 * (m : ℚ) + 1 := h1c
      simp only [Int.cast_natCast]
      linarith
    · have h2 : 7 * m + 1 < ((7 * m + 1) / 5 + 1) * 5 := by omega
      have h2c : ((7 * m + 1 : ℕ) : ℚ) < ((((7 * m + 1) / 5 + 1) * 5 : ℕ) : ℚ) := by
        exact_mod_cast h2
      push_cast at h2c
      have h2q : 7 * (m : ℚ) + 1 < ((((7 * m + 1) / 5 : ℕ) : ℚ) + 1) * 5 := h2c
      simp only [Int.cast_natCast]
      linarith
  have key : ∀ k : ℕ, (((∑ j ∈ Finset.range (k + 1), ((j + 1) % 5 % 2 + 1)) : ℕ) : ℤ) - 2 =
      (((7 * k + 1) / 5 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero =>
        norm_num [Finset.sum_range_succ]
    | succ k ih =>
        have hsum : (∑ j ∈ Finset.range (k + 1 + 1), ((j + 1) % 5 % 2 + 1)) =
            (∑ j ∈ Finset.range (k + 1), ((j + 1) % 5 % 2 + 1)) + ((k + 1 + 1) % 5 % 2 + 1) :=
          Finset.sum_range_succ _ _
        rw [hsum]
        have hk5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
        rcases hk5 with hk | hk | hk | hk | hk
        · have ht : ((k + 1 + 1) % 5 % 2 + 1) = 1 := by omega
          have hd : (7 * (k + 1) + 1) / 5 = (7 * k + 1) / 5 + 1 := by omega
          rw [ht, hd]
          simp only [Nat.cast_add, Nat.cast_one]
          omega
        · have ht : ((k + 1 + 1) % 5 % 2 + 1) = 2 := by omega
          have hd : (7 * (k + 1) + 1) / 5 = (7 * k + 1) / 5 + 2 := by omega
          rw [ht, hd]
          simp only [Nat.cast_add, Nat.cast_one]
          omega
        · have ht : ((k + 1 + 1) % 5 % 2 + 1) = 1 := by omega
          have hd : (7 * (k + 1) + 1) / 5 = (7 * k + 1) / 5 + 1 := by omega
          rw [ht, hd]
          simp only [Nat.cast_add, Nat.cast_one]
          omega
        · have ht : ((k + 1 + 1) % 5 % 2 + 1) = 1 := by omega
          have hd : (7 * (k + 1) + 1) / 5 = (7 * k + 1) / 5 + 1 := by omega
          rw [ht, hd]
          simp only [Nat.cast_add, Nat.cast_one]
          omega
        · have ht : ((k + 1 + 1) % 5 % 2 + 1) = 2 := by omega
          have hd : (7 * (k + 1) + 1) / 5 = (7 * k + 1) / 5 + 2 := by omega
          rw [ht, hd]
          simp only [Nat.cast_add, Nat.cast_one]
          omega
  simp only [P4957657915861416179.a, P4957657915861416179.f1, A047367,
    A047367.P229363764808022562.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hfloor]
  exact key n
