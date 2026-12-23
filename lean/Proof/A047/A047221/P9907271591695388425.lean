import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(and(1, n)-2)²]-2` -/
theorem A047221.P9907271591695388425.correct : A047221.P9907271591695388425.Spec := by
  intro n
  have hB0 : P6161046790502155535.a 0 = 2 := by
    have hlen0 : 0 < ([2] : List ℤ).length := by decide
    simp only [P6161046790502155535.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen0]
    simp
  have hBsucc : ∀ k : ℕ, P6161046790502155535.a (k + 1)
      = 5 * ((k + 1 : ℕ) : ℤ) - P6161046790502155535.a k := by
    intro k
    have hlen : ([2] : List ℤ).length ≤ k + 1 := by
      show 1 ≤ k + 1
      omega
    simp only [P6161046790502155535.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp only [Nat.add_sub_cancel]
    rw [if_pos (show k < k + 1 by omega)]
  have hL0 : P9907271591695388425.a 0 = 2 := by
    norm_num [P9907271591695388425.a, P9907271591695388425.f1]
  have hLsucc : ∀ k : ℕ, P9907271591695388425.a (k + 1)
      = P9907271591695388425.a k + P9907271591695388425.f1 (k + 1) := by
    intro k
    simp only [P9907271591695388425.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    ring
  have hf1 : ∀ m : ℕ, P9907271591695388425.f1 m
      = (((m % 2 : ℕ) : ℤ) - 2) ^ 2 := by
    intro m
    have hland : Nat.land 1 m = m % 2 := by simp
    simp only [P9907271591695388425.f1, SequenceMachineLib.memo_apply]
    rw [hland]
  have hF_rec : ∀ k : ℕ,
      (2 + 5 * (((k + 1) / 2 : ℕ) : ℤ) + (((k + 1) % 2 : ℕ) : ℤ))
        = 5 * ((k + 1 : ℕ) : ℤ)
          - (2 + 5 * ((k / 2 : ℕ) : ℤ) + ((k % 2 : ℕ) : ℤ)) := by
    intro k
    omega
  have hF_f : ∀ k : ℕ,
      (2 + 5 * (((k + 1) / 2 : ℕ) : ℤ) + (((k + 1) % 2 : ℕ) : ℤ))
        = (2 + 5 * ((k / 2 : ℕ) : ℤ) + ((k % 2 : ℕ) : ℤ))
          + P9907271591695388425.f1 (k + 1) := by
    intro k
    rw [hf1]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have h1 : (k + 1) % 2 = 1 := by omega
      have h2 : (k + 1) / 2 = k / 2 := by omega
      rw [h1, h2, hk]
      simp only [Nat.cast_one, Nat.cast_zero]
      ring
    · have h1 : (k + 1) % 2 = 0 := by omega
      have h2 : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [h1, h2, hk]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      ring
  have hBform : ∀ m : ℕ, P6161046790502155535.a m
      = 2 + 5 * ((m / 2 : ℕ) : ℤ) + ((m % 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      rw [hB0]
      norm_num
    | succ k ih =>
      rw [hBsucc k, ih]
      exact (hF_rec k).symm
  have hLform : ∀ m : ℕ, P9907271591695388425.a m
      = 2 + 5 * ((m / 2 : ℕ) : ℤ) + ((m % 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      rw [hL0]
      norm_num
    | succ k ih =>
      rw [hLsucc k, ih]
      exact (hF_f k).symm
  have hA : A047221 (n + 1) = P6161046790502155535.a n := by
    show P6161046790502155535.a ((n + 1) - 1) = P6161046790502155535.a n
    rw [Nat.add_sub_cancel]
  rw [hLform n, hA, hBform n]
