import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2-n%5+n]` -/
theorem A047207.P9158934862998877632.correct : A047207.P9158934862998877632.Spec := by
  classical
  intro n
  have hf : ∀ j, P9158934862998877632.f1 j = 2 - (((j % 5 : ℕ)) : ℤ) + (j : ℤ) := by
    intro j
    simp [P9158934862998877632.f1]
  have hiff : ∀ x : ℕ, (∀ j, P9158934862998877632.f1 j ≠ (x : ℤ)) ↔ x % 5 ≠ 2 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      rw [hf x]
      omega
    · intro hx j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P9158934862998877632.f1 j ≠ (x : ℤ)) m = m - (m + 2) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 5 = 2
      · have hp : ¬ (∀ j, P9158934862998877632.f1 j ≠ (m : ℤ)) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P9158934862998877632.f1 j ≠ (m : ℤ) := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P9158934862998877632.f1 j ≠ (((n + (n + 2) / 4 : ℕ)) : ℤ) := (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P9158934862998877632.f1 j ≠ (x : ℤ)) (n + (n + 2) / 4) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P9158934862998877632.f1 j ≠ (x : ℤ)) n = n + (n + 2) / 4 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P9158934862998877632.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P9158934862998877632.a n = n + (n + 2) / 4 := by
    simp only [P9158934862998877632.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hB : ∀ m, P5182596554560112218.a m = (((m + (m + 2) / 4 : ℕ)) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 5
    · interval_cases m <;> norm_num [P5182596554560112218.a, SequenceMachineLib.rec_of_lt]
    · have hm5 : 5 ≤ m := by omega
      have h1m : m - 1 < m := by omega
      have h4m : m - 4 < m := by omega
      have h5m : m - 5 < m := by omega
      have hrec : P5182596554560112218.a m = P5182596554560112218.a (m - 1) + P5182596554560112218.a (m - 4) - P5182596554560112218.a (m - 5) := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := m) (by simp; omega)
        simpa [P5182596554560112218.a, h1m, h4m, h5m] using h
      rw [hrec, ih (m - 1) (by omega), ih (m - 4) (by omega), ih (m - 5) (by omega)]
      omega
  have hRHS : A047207 (n + 1) = (((n + (n + 2) / 4 : ℕ)) : ℤ) := by
    simpa [A047207] using hB n
  rw [ha, hRHS]
