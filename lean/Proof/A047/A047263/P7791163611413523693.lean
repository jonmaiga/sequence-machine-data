import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n+3-n%6]` -/
theorem A047263.P7791163611413523693.correct : A047263.P7791163611413523693.Spec := by
  classical
  intro n
  have hf : ∀ j, P7791163611413523693.f1 j = (j : ℤ) + 3 - (((j % 6 : ℕ)) : ℤ) := by
    intro j
    simp [P7791163611413523693.f1]
  have hiff : ∀ x : ℕ, (∀ j, P7791163611413523693.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 3 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      rw [hf x]
      omega
    · intro hx j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P7791163611413523693.f1 j ≠ (x : ℤ)) m = m - (m + 2) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 3
      · have hp : ¬ (∀ j, P7791163611413523693.f1 j ≠ (m : ℤ)) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P7791163611413523693.f1 j ≠ (m : ℤ) := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P7791163611413523693.f1 j ≠ (((n + (n + 2) / 5 : ℕ)) : ℤ) := (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P7791163611413523693.f1 j ≠ (x : ℤ)) (n + (n + 2) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P7791163611413523693.f1 j ≠ (x : ℤ)) n = n + (n + 2) / 5 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P7791163611413523693.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P7791163611413523693.a n = n + (n + 2) / 5 := by
    simp only [P7791163611413523693.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hfloor : ⌊(((n : ℤ) - 3 : ℚ) / 5)⌋ = (((n + 2) / 5 : ℕ) : ℤ) - 1 := by
    have h1 : 5 * ((n + 2) / 5) ≤ n + 2 := by omega
    have h2 : n + 2 < 5 * (((n + 2) / 5) + 1) := by omega
    have h1q : (5 : ℚ) * (((n + 2) / 5 : ℕ) : ℚ) ≤ (n : ℚ) + 2 := by exact_mod_cast h1
    have h2q : (n : ℚ) + 2 < (5 : ℚ) * ((((n + 2) / 5 : ℕ) : ℚ) + 1) := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith
    · rw [div_lt_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith
  have hA : A047263 (n + 1) = (n + 1 : ℤ) + ⌊((n : ℤ) - 3 : ℚ) / 5⌋ := rfl
  have hRHS : A047263 (n + 1) = ((n + (n + 2) / 5 : ℕ) : ℤ) := by
    rw [hA, hfloor]
    push_cast
    ring
  rw [ha, hRHS]
