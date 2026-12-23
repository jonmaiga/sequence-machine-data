import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n*(2*(n+1))%3]` -/
theorem A047254.P690459307994442413.correct : A047254.P690459307994442413.Spec := by
  classical
  intro n
  have hf : ∀ j, P690459307994442413.f1 j = j * (2 * (j + 1) % 3) := by
    intro j
    simp [P690459307994442413.f1]
  have hiff : ∀ x : ℕ, (∀ j, P690459307994442413.f1 j ≠ x) ↔
      (x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 5) := by
    intro x
    constructor
    · intro hx
      have hc : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨
          x % 6 = 4 ∨ x % 6 = 5 := by omega
      rcases hc with h | h | h | h | h | h
      · exfalso
        apply hx (3 * (x / 6))
        rw [hf]
        have hfac : 2 * (3 * (x / 6) + 1) % 3 = 2 := by omega
        rw [hfac]
        omega
      · exfalso
        apply hx x
        rw [hf]
        have hfac : 2 * (x + 1) % 3 = 1 := by omega
        rw [hfac]
        omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso
        apply hx x
        rw [hf]
        have hfac : 2 * (x + 1) % 3 = 1 := by omega
        rw [hfac]
        omega
      · exact Or.inr (Or.inr h)
    · intro hx j hj
      rw [hf] at hj
      have hc : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hc with h | h | h
      · have hfac : 2 * (j + 1) % 3 = 2 := by omega
        rw [hfac] at hj
        omega
      · have hfac : 2 * (j + 1) % 3 = 1 := by omega
        rw [hfac] at hj
        omega
      · have hfac : 2 * (j + 1) % 3 = 0 := by omega
        rw [hfac] at hj
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P690459307994442413.f1 j ≠ x) m =
        3 * (m / 6) + (if m % 6 ≤ 2 then 0 else if m % 6 ≤ 3 then 1 else
          if m % 6 ≤ 4 then 2 else 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hp : (∀ j, P690459307994442413.f1 j ≠ m)
      · rw [if_pos hp]
        have hm := (hiff m).mp hp
        split_ifs <;> omega
      · rw [if_neg hp]
        have hm : ¬ (m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 5) := by
          intro h
          exact hp ((hiff m).mpr h)
        split_ifs <;> omega
  have hp_g : ∀ k, ∀ j, P690459307994442413.f1 j ≠
      (6 * (k / 3) + k % 3 + 2 + (k % 3) / 2) := by
    intro k
    apply (hiff _).mpr
    have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hc with h | h | h
    · left
      omega
    · right
      left
      omega
    · right
      right
      omega
  have hcount_g : ∀ k,
      Nat.count (fun x : ℕ => ∀ j, P690459307994442413.f1 j ≠ x)
        (6 * (k / 3) + k % 3 + 2 + (k % 3) / 2) = k := by
    intro k
    rw [hcount]
    have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hc with h | h | h <;> split_ifs <;> omega
  have hnth : ∀ k, Nat.nth (fun x : ℕ => ∀ j, P690459307994442413.f1 j ≠ x) k =
      6 * (k / 3) + k % 3 + 2 + (k % 3) / 2 := by
    intro k
    have h := Nat.nth_count
      (p := fun x : ℕ => ∀ j, P690459307994442413.f1 j ≠ x) (hp_g k)
    rw [hcount_g k] at h
    exact h
  have ha : (P690459307994442413.a n : ℤ) =
      (((6 * (n / 3) + n % 3 + 2 + (n % 3) / 2 : ℕ)) : ℤ) := by
    congr 1
    simp only [P690459307994442413.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth n
  have hA : ∀ t, A047254 (t + 1) = A047254.P975492896153018350.a t := by
    intro t
    simp [A047254]
  have hRHS : ∀ k, A047254 (k + 1) =
      (((6 * (k / 3) + k % 3 + 2 + (k % 3) / 2 : ℕ)) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rw [hA k]
      by_cases hk : k < 4
      · interval_cases k <;>
          norm_num [A047254.P975492896153018350.a, SequenceMachineLib.rec_of_lt]
      · have hk4 : 4 ≤ k := by omega
        have hrec : A047254.P975492896153018350.a k =
            A047254.P975492896153018350.a (k - 1) +
            A047254.P975492896153018350.a (k - 3) -
            A047254.P975492896153018350.a (k - 4) := by
          simp only [A047254.P975492896153018350.a]
          rw [SequenceMachineLib.rec_of_le _ _ (by simp; omega)]
          simp [(show k - 1 < k by omega), (show k - 3 < k by omega),
            (show k - 4 < k by omega)]
        have e1 : A047254.P975492896153018350.a (k - 1) =
            (((6 * ((k - 1) / 3) + (k - 1) % 3 + 2 + ((k - 1) % 3) / 2 : ℕ)) : ℤ) := by
          have h1 := ih (k - 1) (by omega)
          rw [hA (k - 1)] at h1
          exact h1
        have e3 : A047254.P975492896153018350.a (k - 3) =
            (((6 * ((k - 3) / 3) + (k - 3) % 3 + 2 + ((k - 3) % 3) / 2 : ℕ)) : ℤ) := by
          have h3 := ih (k - 3) (by omega)
          rw [hA (k - 3)] at h3
          exact h3
        have e4 : A047254.P975492896153018350.a (k - 4) =
            (((6 * ((k - 4) / 3) + (k - 4) % 3 + 2 + ((k - 4) % 3) / 2 : ℕ)) : ℤ) := by
          have h4 := ih (k - 4) (by omega)
          rw [hA (k - 4)] at h4
          exact h4
        rw [hrec, e1, e3, e4]
        omega
  rw [ha, hRHS n]
