import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n-(n+1)%7]` -/
theorem A047368.P11115216445103638785.correct : A047368.P11115216445103638785.Spec := by
  classical
  intro n
  have hf : ∀ j, P11115216445103638785.f1 j = (j : ℤ) - (((j + 1) % 7 : ℕ) : ℤ) := by
    intro j
    simp [P11115216445103638785.f1]
  have hiff : ∀ x : ℕ, (∀ j, P11115216445103638785.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      rw [hf x]
      omega
    · intro hx j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P11115216445103638785.f1 j ≠ (x : ℤ)) m = m - m / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 7 = 6
      · have hp : ¬ (∀ j, P11115216445103638785.f1 j ≠ (m : ℤ)) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P11115216445103638785.f1 j ≠ (m : ℤ) := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P11115216445103638785.f1 j ≠ (((7 * n / 6 : ℕ)) : ℤ) := (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P11115216445103638785.f1 j ≠ (x : ℤ)) (7 * n / 6) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P11115216445103638785.f1 j ≠ (x : ℤ)) n = 7 * n / 6 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P11115216445103638785.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P11115216445103638785.a n = 7 * n / 6 := by
    simp only [P11115216445103638785.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047368 (n + 1) = (((7 * n / 6 : ℕ)) : ℤ) := by
    simp only [A047368, A047368.P644137771034393929.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    have h1 : (7 * n / 6 : ℕ) * 6 ≤ 7 * n := by omega
    have h2 : 7 * n < ((7 * n / 6 : ℕ) + 1) * 6 := by omega
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 6 by norm_num)]
      exact_mod_cast h1
    · rw [div_lt_iff₀ (show (0 : ℚ) < 6 by norm_num)]
      exact_mod_cast h2
  rw [ha, hRHS]
