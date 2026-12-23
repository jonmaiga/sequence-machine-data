import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n-(n+1)%6]` -/
theorem A047226.P15322747666603770628.correct : A047226.P15322747666603770628.Spec := by
  classical
  intro n
  have hf : ∀ j, P15322747666603770628.f1 j = (j : ℤ) - (((j + 1) % 6 : ℕ) : ℤ) := by
    intro j
    simp [P15322747666603770628.f1]
  have hiff : ∀ x : ℕ, (∀ j, P15322747666603770628.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 5 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      rw [hf x]
      omega
    · intro hx j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P15322747666603770628.f1 j ≠ (x : ℤ)) m = m - m / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 5
      · have hp : ¬ (∀ j, P15322747666603770628.f1 j ≠ (m : ℤ)) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P15322747666603770628.f1 j ≠ (m : ℤ) := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P15322747666603770628.f1 j ≠ (((6 * n / 5 : ℕ)) : ℤ) := (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P15322747666603770628.f1 j ≠ (x : ℤ)) (6 * n / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P15322747666603770628.f1 j ≠ (x : ℤ)) n = 6 * n / 5 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P15322747666603770628.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P15322747666603770628.a n = 6 * n / 5 := by
    simp only [P15322747666603770628.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047226 (n + 1) = (((6 * n / 5 : ℕ)) : ℤ) := by
    have h_expand : A047226 (n + 1) = ⌊(6 * n : ℚ) / 5⌋ := rfl
    rw [h_expand, Int.floor_eq_iff]
    have h1 : (6 * n / 5 : ℕ) * 5 ≤ 6 * n := by omega
    have h2 : 6 * n < ((6 * n / 5 : ℕ) + 1) * 5 := by omega
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      exact_mod_cast h1
    · rw [div_lt_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      exact_mod_cast h2
  rw [ha, hRHS]
