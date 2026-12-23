import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n-n²%5]` -/
theorem A047216.P8734084320246878379.correct : A047216.P8734084320246878379.Spec := by
  classical
    intro n
    have hf : ∀ j, P8734084320246878379.f1 j = (j : ℤ) - ((j ^ 2 % 5 : ℕ) : ℤ) := by
      intro j
      simp [P8734084320246878379.f1]
    have hiff : ∀ x : ℕ, (∀ j, P8734084320246878379.f1 j ≠ (x : ℤ)) ↔
        x % 5 = 1 ∨ x % 5 = 2 := by
      intro x
      constructor
      · intro hx
        by_contra hcon
        push Not at hcon
        have hbound : x % 5 < 5 := Nat.mod_lt x (by norm_num)
        have h034 : x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
        rcases h034 with h | h | h
        · apply hx x
          rw [hf x]
          have hsq : x ^ 2 % 5 = 0 := by
            rw [pow_two, Nat.mul_mod, h]
          rw [hsq]
          simp
        · apply hx (x + 1)
          rw [hf (x + 1)]
          have hsq : (x + 1) ^ 2 % 5 = 1 := by
            rw [pow_two, Nat.mul_mod]
            have h1 : (x + 1) % 5 = 4 := by omega
            rw [h1]
          rw [hsq]
          omega
        · apply hx (x + 4)
          rw [hf (x + 4)]
          have hsq : (x + 4) ^ 2 % 5 = 4 := by
            rw [pow_two, Nat.mul_mod]
            have h1 : (x + 4) % 5 = 3 := by omega
            rw [h1]
          rw [hsq]
          omega
      · intro hx j hj
        rw [hf j] at hj
        have hr : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by
          have hb := Nat.mod_lt j (show 0 < 5 by norm_num)
          omega
        rcases hr with h | h | h | h | h <;> rw [pow_two, Nat.mul_mod, h] at hj <;>
          norm_num at hj <;> omega
    have hcount : ∀ m : ℕ,
        Nat.count (fun x : ℕ => ∀ j, P8734084320246878379.f1 j ≠ (x : ℤ)) m =
          2 * (m / 5) + min (m % 5 - 1) 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.count_succ, ih]
        have hr : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
          have hb := Nat.mod_lt m (show 0 < 5 by norm_num)
          omega
        rcases hr with h | h | h | h | h
        · have hp : ¬ (∀ j, P8734084320246878379.f1 j ≠ (m : ℤ)) := by
            intro hpall
            have hm := (hiff m).mp hpall
            omega
          rw [if_neg hp]
          omega
        · have hp : ∀ j, P8734084320246878379.f1 j ≠ (m : ℤ) :=
            (hiff m).mpr (Or.inl h)
          rw [if_pos hp]
          omega
        · have hp : ∀ j, P8734084320246878379.f1 j ≠ (m : ℤ) :=
            (hiff m).mpr (Or.inr h)
          rw [if_pos hp]
          omega
        · have hp : ¬ (∀ j, P8734084320246878379.f1 j ≠ (m : ℤ)) := by
            intro hpall
            have hm := (hiff m).mp hpall
            omega
          rw [if_neg hp]
          omega
        · have hp : ¬ (∀ j, P8734084320246878379.f1 j ≠ (m : ℤ)) := by
            intro hpall
            have hm := (hiff m).mp hpall
            omega
          rw [if_neg hp]
          omega
    have hP : ∀ k, A047216.P8081485729369326129.a k =
        5 * (k / 2) + 1 + (k % 2) := by
      intro k
      refine Nat.strong_induction_on k ?_
      intro k ih
      by_cases hk0 : k = 0
      · subst hk0
        norm_num [A047216.P8081485729369326129.a, SequenceMachineLib.rec_of_lt]
      · have hlt : k - 1 < k := by omega
        have hstep : A047216.P8081485729369326129.a k =
            5 * (k + 1) - A047216.P8081485729369326129.a (k - 1) - 7 := by
          simp only [A047216.P8081485729369326129.a]
          rw [SequenceMachineLib.rec_of_le _ _ (by show 1 ≤ k; omega)]
          simp [hlt]
        rw [hstep, ih (k - 1) hlt]
        have hb : k % 2 = 0 ∨ k % 2 = 1 := by
          have hlt2 := Nat.mod_lt k (show 0 < 2 by norm_num)
          omega
        rcases hb with h | h <;> omega
    have hp_g : ∀ j, P8734084320246878379.f1 j ≠
        ((5 * (n / 2) + 1 + (n % 2) : ℕ) : ℤ) := by
      apply (hiff _).mpr
      have hb : n % 2 = 0 ∨ n % 2 = 1 := by
        have hlt := Nat.mod_lt n (show 0 < 2 by norm_num)
        omega
      rcases hb with h | h <;> omega
    have hcount_g : Nat.count
        (fun x : ℕ => ∀ j, P8734084320246878379.f1 j ≠ (x : ℤ))
        (5 * (n / 2) + 1 + (n % 2)) = n := by
      rw [hcount]
      have hb : n % 2 = 0 ∨ n % 2 = 1 := by
        have hlt := Nat.mod_lt n (show 0 < 2 by norm_num)
        omega
      rcases hb with h | h <;> omega
    have hnth : Nat.nth (fun x : ℕ => ∀ j, P8734084320246878379.f1 j ≠ (x : ℤ)) n =
        5 * (n / 2) + 1 + (n % 2) := by
      have h := Nat.nth_count
        (p := fun x : ℕ => ∀ j, P8734084320246878379.f1 j ≠ (x : ℤ)) hp_g
      rw [hcount_g] at h
      exact h
    have ha : P8734084320246878379.a n =
        5 * (n / 2) + 1 + (n % 2) := by
      simp only [P8734084320246878379.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      exact hnth
    have hRHS : A047216 (n + 1) =
        ((5 * (n / 2) + 1 + (n % 2) : ℕ) : ℤ) := by
      simp only [A047216, Nat.add_sub_cancel]
      exact_mod_cast hP n
    rw [ha, hRHS]
