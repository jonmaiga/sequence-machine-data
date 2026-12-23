import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n-n²%6]` -/
theorem A047255.P3473734336583860353.correct : A047255.P3473734336583860353.Spec := by
  classical
  intro n
  have hf : ∀ j, P3473734336583860353.f1 j = (j : ℤ) - ((j ^ 2 % 6 : ℕ) : ℤ) := by
    intro j
    simp [P3473734336583860353.f1]
  have hiff : ∀ x : ℕ, (∀ j, P3473734336583860353.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      push_neg at hcon
      have hbound : x % 6 < 6 := Nat.mod_lt x (by norm_num)
      have h04 : x % 6 = 0 ∨ x % 6 = 4 := by omega
      rcases h04 with h | h
      · apply hx x
        rw [hf x]
        have hsq : x ^ 2 % 6 = 0 := by
          rw [pow_two, Nat.mul_mod, h]
        rw [hsq]
        simp
      · apply hx (x + 1)
        rw [hf (x + 1)]
        have hsq : (x + 1) ^ 2 % 6 = 1 := by
          rw [pow_two, Nat.mul_mod]
          have h1 : (x + 1) % 6 = 5 := by omega
          rw [h1]
        rw [hsq]
        omega
    · intro hx j hj
      rw [hf j] at hj
      have hr : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by
        have hb := Nat.mod_lt j (show 0 < 6 by norm_num)
        omega
      rcases hr with h | h | h | h | h | h <;> rw [pow_two, Nat.mul_mod, h] at hj <;>
        norm_num at hj <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P3473734336583860353.f1 j ≠ (x : ℤ)) m =
        4 * (m / 6) + min (m % 6 - 1) 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hr : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
        have hb := Nat.mod_lt m (show 0 < 6 by norm_num)
        omega
      rcases hr with h | h | h | h | h | h
      · have hp : ¬ (∀ j, P3473734336583860353.f1 j ≠ (m : ℤ)) := by
          intro hpall
          have hm := (hiff m).mp hpall
          omega
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P3473734336583860353.f1 j ≠ (m : ℤ) :=
          (hiff m).mpr (Or.inl h)
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P3473734336583860353.f1 j ≠ (m : ℤ) :=
          (hiff m).mpr (Or.inr (Or.inl h))
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P3473734336583860353.f1 j ≠ (m : ℤ) :=
          (hiff m).mpr (Or.inr (Or.inr (Or.inl h)))
        rw [if_pos hp]
        omega
      · have hp : ¬ (∀ j, P3473734336583860353.f1 j ≠ (m : ℤ)) := by
          intro hpall
          have hm := (hiff m).mp hpall
          omega
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P3473734336583860353.f1 j ≠ (m : ℤ) :=
          (hiff m).mpr (Or.inr (Or.inr (Or.inr h)))
        rw [if_pos hp]
        omega
  have hP : ∀ k, A047255.P1071511240433996966.a k =
      6 * (k / 4) + (k % 4) + 1 + (k % 4) / 3 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;>
        norm_num [A047255.P1071511240433996966.a, SequenceMachineLib.rec_of_lt]
    · push_neg at hk
      have hstep : A047255.P1071511240433996966.a k =
          A047255.P1071511240433996966.a (k - 4) + 6 := by
        simp only [A047255.P1071511240433996966.a]
        rw [SequenceMachineLib.rec_of_le _ _ (by show 4 ≤ k; omega)]
        have hlt : k - 4 < k := by omega
        simp [hlt]
      rw [hstep, ih (k - 4) (by omega)]
      omega
  have hp_g : ∀ j, P3473734336583860353.f1 j ≠
      ((6 * (n / 4) + (n % 4) + 1 + (n % 4) / 3 : ℕ) : ℤ) := by
    apply (hiff _).mpr
    have hb : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
      omega
    rcases hb with h | h | h | h <;> omega
  have hcount_g : Nat.count
      (fun x : ℕ => ∀ j, P3473734336583860353.f1 j ≠ (x : ℤ))
      (6 * (n / 4) + (n % 4) + 1 + (n % 4) / 3) = n := by
    rw [hcount]
    have hb : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
      omega
    rcases hb with h | h | h | h <;> omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P3473734336583860353.f1 j ≠ (x : ℤ)) n =
      6 * (n / 4) + (n % 4) + 1 + (n % 4) / 3 := by
    have h := Nat.nth_count
      (p := fun x : ℕ => ∀ j, P3473734336583860353.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P3473734336583860353.a n =
      6 * (n / 4) + (n % 4) + 1 + (n % 4) / 3 := by
    simp only [P3473734336583860353.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047255 (n + 1) =
      ((6 * (n / 4) + (n % 4) + 1 + (n % 4) / 3 : ℕ) : ℤ) := by
    simp only [A047255, Nat.add_sub_cancel]
    rw [hP n]
  rw [ha, hRHS]
