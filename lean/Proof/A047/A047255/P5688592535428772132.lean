import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n%2+3*n]` -/
theorem A047255.P5688592535428772132.correct : A047255.P5688592535428772132.Spec := by
  classical
  intro n
  have hf : ∀ j, P5688592535428772132.f1 j = j % 2 + 3 * j := by
    intro j
    simp [P5688592535428772132.f1]
  have hiff : ∀ x : ℕ, (∀ j, P5688592535428772132.f1 j ≠ x) ↔ x % 6 ≠ 0 ∧ x % 6 ≠ 4 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro h0
        apply hx (2 * (x / 6))
        rw [hf]
        omega
      · intro h4
        apply hx (2 * (x / 6) + 1)
        rw [hf]
        omega
    · rintro ⟨h0, h4⟩ j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P5688592535428772132.f1 j ≠ x) m = m - (m + 5) / 6 - (m + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hcases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hcases with h | h | h | h | h | h
      · have hp : ¬ (∀ j, P5688592535428772132.f1 j ≠ m) := fun hh => ((hiff m).mp hh).1 h
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P5688592535428772132.f1 j ≠ m := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P5688592535428772132.f1 j ≠ m := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P5688592535428772132.f1 j ≠ m := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp]
        omega
      · have hp : ¬ (∀ j, P5688592535428772132.f1 j ≠ m) := fun hh => ((hiff m).mp hh).2 h
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P5688592535428772132.f1 j ≠ m := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp]
        omega
  have hb : ∀ k, A047255.P1071511240433996966.a k = k + 2 * (k / 4) + 1 + (k % 4) / 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> norm_num [A047255.P1071511240433996966.a, SequenceMachineLib.rec_of_lt]
      · have hk4 : 4 ≤ k := by omega
        have hlt : k - 4 < k := by omega
        have ih' := ih (k - 4) hlt
        have hrec := SequenceMachineLib.rec_of_le [1, 2, 3, 5] (fun n a => a (n - 4) + 6) (n := k) hk4
        simp only [A047255.P1071511240433996966.a] at ih' ⊢
        rw [hrec]
        dsimp only
        rw [if_pos hlt, ih']
        omega
  have hcases4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hp0 : (n + 2 * (n / 4) + 1 + (n % 4) / 3) % 6 ≠ 0 := by
    rcases hcases4 with h | h | h | h <;> omega
  have hp4 : (n + 2 * (n / 4) + 1 + (n % 4) / 3) % 6 ≠ 4 := by
    have hcases4' : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hcases4' with h | h | h | h <;> omega
  have hp_g : ∀ j, P5688592535428772132.f1 j ≠ (n + 2 * (n / 4) + 1 + (n % 4) / 3) := (hiff _).mpr ⟨hp0, hp4⟩
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P5688592535428772132.f1 j ≠ x) (n + 2 * (n / 4) + 1 + (n % 4) / 3) = n := by
    rw [hcount]
    have hcases4' : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hcases4' with h | h | h | h <;> omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P5688592535428772132.f1 j ≠ x) n = n + 2 * (n / 4) + 1 + (n % 4) / 3 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P5688592535428772132.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P5688592535428772132.a n = n + 2 * (n / 4) + 1 + (n % 4) / 3 := by
    simp only [P5688592535428772132.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047255 (n + 1) = ((A047255.P1071511240433996966.a n : ℕ) : ℤ) := rfl
  rw [ha, hRHS, hb n]
