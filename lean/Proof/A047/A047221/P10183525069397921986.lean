import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n+1-n²%5]` -/
theorem A047221.P10183525069397921986.correct : A047221.P10183525069397921986.Spec := by
  classical
  intro n
  have hf : ∀ j, P10183525069397921986.f1 j = (j + 1 : ℤ) - ((j ^ 2 % 5 : ℕ) : ℤ) := by
    intro j
    simp [P10183525069397921986.f1]
  have hiff : ∀ x : ℕ, (∀ j, P10183525069397921986.f1 j ≠ (x : ℤ)) ↔
      x % 5 = 2 ∨ x % 5 = 3 := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      push_neg at hcon
      have hbound : x % 5 < 5 := Nat.mod_lt x (by norm_num)
      have h014 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 4 := by omega
      rcases h014 with h | h | h
      · apply hx (x + 3)
        rw [hf (x + 3)]
        have hsq : (x + 3) ^ 2 % 5 = 4 := by
          rw [pow_two, Nat.mul_mod]
          have h1 : (x + 3) % 5 = 3 := by omega
          rw [h1]
        rw [hsq]
        omega
      · apply hx x
        rw [hf x]
        have hsq : x ^ 2 % 5 = 1 := by
          rw [pow_two, Nat.mul_mod, h]
        rw [hsq]
        omega
      · apply hx x
        rw [hf x]
        have hsq : x ^ 2 % 5 = 1 := by
          rw [pow_two, Nat.mul_mod, h]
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
      Nat.count (fun x : ℕ => ∀ j, P10183525069397921986.f1 j ≠ (x : ℤ)) m =
        2 * (m / 5) + min (m % 5 - 2) 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hr : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
        have hb := Nat.mod_lt m (show 0 < 5 by norm_num)
        omega
      rcases hr with h | h | h | h | h
      · have hp : ¬ (∀ j, P10183525069397921986.f1 j ≠ (m : ℤ)) := by
          intro hpall
          have hm := (hiff m).mp hpall
          omega
        rw [if_neg hp]
        omega
      · have hp : ¬ (∀ j, P10183525069397921986.f1 j ≠ (m : ℤ)) := by
          intro hpall
          have hm := (hiff m).mp hpall
          omega
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P10183525069397921986.f1 j ≠ (m : ℤ) :=
          (hiff m).mpr (Or.inl h)
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P10183525069397921986.f1 j ≠ (m : ℤ) :=
          (hiff m).mpr (Or.inr h)
        rw [if_pos hp]
        omega
      · have hp : ¬ (∀ j, P10183525069397921986.f1 j ≠ (m : ℤ)) := by
          intro hpall
          have hm := (hiff m).mp hpall
          omega
        rw [if_neg hp]
        omega
  have hP : ∀ k, A047221.P6161046790502155535.a k =
      ((5 * (k / 2) + 2 + (k % 2) : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    have heq : ∀ t : ℕ, 1 ≤ t → A047221.P6161046790502155535.a t =
        (5 * (t : ℤ)) - A047221.P6161046790502155535.a (t - 1) := by
      intro t ht
      have hlt : t - 1 < t := by omega
      simp only [A047221.P6161046790502155535.a]
      rw [SequenceMachineLib.rec_of_le _ _ (by simpa using ht)]
      simp [hlt]
    have h0 : A047221.P6161046790502155535.a 0 = 2 := by
      norm_num [A047221.P6161046790502155535.a, SequenceMachineLib.rec_of_lt]
    by_cases hk : k < 2
    · interval_cases k
      · norm_num [A047221.P6161046790502155535.a, SequenceMachineLib.rec_of_lt]
      · rw [heq 1 (by norm_num)]
        norm_num [h0]
    · push_neg at hk
      have hstep : A047221.P6161046790502155535.a k =
          A047221.P6161046790502155535.a (k - 2) + 5 := by
        rw [heq k (by omega), heq (k - 1) (by omega)]
        have hkk : k - 1 - 1 = k - 2 := by omega
        rw [hkk]
        omega
      rw [hstep, ih (k - 2) (by omega)]
      have hnat : 5 * ((k - 2) / 2) + 2 + ((k - 2) % 2) + 5 =
          5 * (k / 2) + 2 + (k % 2) := by omega
      exact_mod_cast hnat
  have hp_g : ∀ j, P10183525069397921986.f1 j ≠
      ((5 * (n / 2) + 2 + (n % 2) : ℕ) : ℤ) := by
    apply (hiff _).mpr
    have hb : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hb with h | h <;> omega
  have hcount_g : Nat.count
      (fun x : ℕ => ∀ j, P10183525069397921986.f1 j ≠ (x : ℤ))
      (5 * (n / 2) + 2 + (n % 2)) = n := by
    rw [hcount]
    have hb : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hb with h | h <;> omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P10183525069397921986.f1 j ≠ (x : ℤ)) n =
      5 * (n / 2) + 2 + (n % 2) := by
    have h := Nat.nth_count
      (p := fun x : ℕ => ∀ j, P10183525069397921986.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P10183525069397921986.a n =
      5 * (n / 2) + 2 + (n % 2) := by
    simp only [P10183525069397921986.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047221 (n + 1) =
      ((5 * (n / 2) + 2 + (n % 2) : ℕ) : ℤ) := by
    simp only [A047221, Nat.add_sub_cancel]
    rw [hP n]
  rw [ha, hRHS]
