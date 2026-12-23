import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[(2-n%3)*n]` -/
theorem A047254.P554431083950457155.correct : A047254.P554431083950457155.Spec := by
  classical
  intro n
  have hf : ∀ j, P554431083950457155.f1 j = (2 - (((j % 3 : ℕ)) : ℤ)) * (j : ℤ) := by
    intro j
    simp [P554431083950457155.f1]
  have hiff : ∀ x : ℕ, (∀ j, P554431083950457155.f1 j ≠ (x : ℤ)) ↔ (x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 5) := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      have hx6 : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 := by omega
      rcases hx6 with h0 | h0 | h0
      · apply hx (x / 2)
        rw [hf]
        have h1 : (x / 2) % 3 = 0 := by omega
        rw [h1]
        omega
      · apply hx x
        rw [hf]
        have h1 : x % 3 = 1 := by omega
        rw [h1]
        omega
      · apply hx x
        rw [hf]
        have h1 : x % 3 = 1 := by omega
        rw [h1]
        omega
    · intro hx j hj
      rw [hf j] at hj
      have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hmod with h0 | h0 | h0
      · rw [h0] at hj
        omega
      · rw [h0] at hj
        omega
      · rw [h0] at hj
        omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P554431083950457155.f1 j ≠ (x : ℤ)) m = m / 2 - (if m % 6 = 2 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hm6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hm6 with h0 | h0 | h0 | h0 | h0 | h0
      · have hp : ¬ (∀ j, P554431083950457155.f1 j ≠ (m : ℤ)) := by
          intro h
          have hh := (hiff m).mp h
          omega
        rw [if_neg hp, if_neg (show ¬ m % 6 = 2 by omega), if_neg (show ¬ (m + 1) % 6 = 2 by omega)]
        omega
      · have hp : ¬ (∀ j, P554431083950457155.f1 j ≠ (m : ℤ)) := by
          intro h
          have hh := (hiff m).mp h
          omega
        rw [if_neg hp, if_neg (show ¬ m % 6 = 2 by omega), if_pos (show (m + 1) % 6 = 2 by omega)]
        omega
      · have hp : ∀ j, P554431083950457155.f1 j ≠ (m : ℤ) := (hiff m).mpr (by omega)
        rw [if_pos hp, if_pos h0, if_neg (show ¬ (m + 1) % 6 = 2 by omega)]
        omega
      · have hp : ∀ j, P554431083950457155.f1 j ≠ (m : ℤ) := (hiff m).mpr (by omega)
        rw [if_pos hp, if_neg (show ¬ m % 6 = 2 by omega), if_neg (show ¬ (m + 1) % 6 = 2 by omega)]
        omega
      · have hp : ¬ (∀ j, P554431083950457155.f1 j ≠ (m : ℤ)) := by
          intro h
          have hh := (hiff m).mp h
          omega
        rw [if_neg hp, if_neg (show ¬ m % 6 = 2 by omega), if_neg (show ¬ (m + 1) % 6 = 2 by omega)]
        omega
      · have hp : ∀ j, P554431083950457155.f1 j ≠ (m : ℤ) := (hiff m).mpr (by omega)
        rw [if_pos hp, if_neg (show ¬ m % 6 = 2 by omega), if_neg (show ¬ (m + 1) % 6 = 2 by omega)]
        omega
  have hp_g : ∀ j, P554431083950457155.f1 j ≠ (((if n % 3 = 0 then 2 * n + 2 else 2 * n + 1 : ℕ)) : ℤ) := by
    apply (hiff _).mpr
    by_cases hn3 : n % 3 = 0
    · rw [if_pos hn3]
      omega
    · rw [if_neg hn3]
      omega
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P554431083950457155.f1 j ≠ (x : ℤ)) (if n % 3 = 0 then 2 * n + 2 else 2 * n + 1) = n := by
    rw [hcount]
    by_cases hn3 : n % 3 = 0
    · rw [if_pos hn3, if_pos (show (2 * n + 2) % 6 = 2 by omega)]
      omega
    · rw [if_neg hn3, if_neg (show ¬ (2 * n + 1) % 6 = 2 by omega)]
      omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P554431083950457155.f1 j ≠ (x : ℤ)) n = (if n % 3 = 0 then 2 * n + 2 else 2 * n + 1) := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P554431083950457155.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P554431083950457155.a n = (if n % 3 = 0 then 2 * n + 2 else 2 * n + 1) := by
    simp only [P554431083950457155.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hb0 : A047254.P975492896153018350.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 0 < ([2, 3, 5, 8] : List ℤ).length by show (0 : ℕ) < 4; omega)
    simpa [A047254.P975492896153018350.a] using h
  have hb1 : A047254.P975492896153018350.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 1 < ([2, 3, 5, 8] : List ℤ).length by show (1 : ℕ) < 4; omega)
    simpa [A047254.P975492896153018350.a] using h
  have hb2 : A047254.P975492896153018350.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 2 < ([2, 3, 5, 8] : List ℤ).length by show (2 : ℕ) < 4; omega)
    simpa [A047254.P975492896153018350.a] using h
  have hb3 : A047254.P975492896153018350.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 3 < ([2, 3, 5, 8] : List ℤ).length by show (3 : ℕ) < 4; omega)
    simpa [A047254.P975492896153018350.a] using h
  have hb : ∀ n, A047254.P975492896153018350.a n = (((if n % 3 = 0 then 2 * n + 2 else 2 * n + 1 : ℕ)) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn4 : n < 4
    · interval_cases n <;> simp [hb0, hb1, hb2, hb3]
    · have hn : 4 ≤ n := by omega
      have hstep : A047254.P975492896153018350.a n = A047254.P975492896153018350.a (n - 1) + A047254.P975492896153018350.a (n - 3) - A047254.P975492896153018350.a (n - 4) := by
        simp only [A047254.P975492896153018350.a]
        rw [SequenceMachineLib.rec_of_le _ _ (show ([2, 3, 5, 8] : List ℤ).length ≤ n by show 4 ≤ n; omega)]
        dsimp only
        rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)]
      rw [hstep, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0 | h0 | h0
      · rw [if_neg (show ¬ ((n - 1) % 3 = 0) by omega), if_pos (show (n - 3) % 3 = 0 by omega), if_neg (show ¬ ((n - 4) % 3 = 0) by omega), if_pos h0]
        omega
      · rw [if_pos (show (n - 1) % 3 = 0 by omega), if_neg (show ¬ ((n - 3) % 3 = 0) by omega), if_pos (show (n - 4) % 3 = 0 by omega), if_neg (show ¬ (n % 3 = 0) by omega)]
        omega
      · rw [if_neg (show ¬ ((n - 1) % 3 = 0) by omega), if_neg (show ¬ ((n - 3) % 3 = 0) by omega), if_neg (show ¬ ((n - 4) % 3 = 0) by omega), if_neg (show ¬ (n % 3 = 0) by omega)]
        omega
  have hA : A047254 (n + 1) = A047254.P975492896153018350.a n := by
    simp [A047254]
  rw [ha, hA, hb]
