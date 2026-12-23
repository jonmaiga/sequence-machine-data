import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n-n%5]` -/
theorem A047201.P9539007763117236078.correct : A047201.P9539007763117236078.Spec := by
  classical
  intro n
  have hf : ∀ j, P9539007763117236078.f1 j = (j : ℤ) - (((j % 5 : ℕ)) : ℤ) := by
    intro j
    simp [P9539007763117236078.f1]
  have hiff : ∀ x : ℕ, (∀ j, P9539007763117236078.f1 j ≠ (x : ℤ)) ↔ x % 5 ≠ 0 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      rw [hf x]
      omega
    · intro hx j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P9539007763117236078.f1 j ≠ (x : ℤ)) m = m - (m + 4) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 5 = 0
      · have hp : ¬ (∀ j, P9539007763117236078.f1 j ≠ (m : ℤ)) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P9539007763117236078.f1 j ≠ (m : ℤ) := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P9539007763117236078.f1 j ≠ (((n + 1 + n / 4 : ℕ)) : ℤ) := (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P9539007763117236078.f1 j ≠ (x : ℤ)) (n + 1 + n / 4) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P9539007763117236078.f1 j ≠ (x : ℤ)) n = n + 1 + n / 4 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P9539007763117236078.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P9539007763117236078.a n = n + 1 + n / 4 := by
    simp only [P9539007763117236078.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hfloor : ⌊((n : ℚ) + 4) / 4⌋ = (((n / 4 + 1 : ℕ)) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : (n / 4 + 1) * 4 ≤ n + 4 := by omega
    have h2 : n + 4 < ((n / 4 + 1) + 1) * 4 := by omega
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 4 by norm_num)]
      exact_mod_cast h1
    · rw [div_lt_iff₀ (show (0 : ℚ) < 4 by norm_num)]
      exact_mod_cast h2
  have hA : A047201 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 4) / 4⌋ := rfl
  have hRHS : A047201 (n + 1) = ((n + 1 + n / 4 : ℕ) : ℤ) := by
    rw [hA, hfloor]
    push_cast
    ring
  rw [ha, hRHS]
