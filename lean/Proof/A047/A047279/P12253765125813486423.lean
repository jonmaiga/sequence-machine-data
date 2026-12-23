import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[(n+1)%7+n-1, n+3]` -/
theorem A047279.P12253765125813486423.correct : A047279.P12253765125813486423.Spec := by
  intro n
  have hiff : ∀ j : ℕ, (P12253765125813486423.f1 j < (P12253765125813486423.f2 j : ℤ)) ↔ ((j + 1) % 7 < 4) := by
    intro j
    simp only [P12253765125813486423.f1, P12253765125813486423.f2, SequenceMachineLib.memo_apply, Nat.cast_add, Nat.cast_ofNat]
    omega
  have hnth_nat : ∀ (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] (k : ℕ), (∀ j, p j ↔ q j) → Nat.nth p k = Nat.nth q k := by
    intro p q ip iq k h
    have hpq : p = q := funext fun j => propext (h j)
    subst hpq
    have hi : ip = iq := Subsingleton.elim _ _
    cases hi
    rfl
  have hqg : ∀ k : ℕ, ((k + 3 * ((k + 1) / 4)) + 1) % 7 < 4 := by
    intro k
    omega
  have hcount : ∀ k : ℕ, Nat.count (fun j : ℕ => (j + 1) % 7 < 4) (k + 3 * ((k + 1) / 4)) = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : k % 4 = 2
      · have hn1 : ¬ (((k + 3 * ((k + 1) / 4)) + 1) + 1) % 7 < 4 := by omega
        have hn2 : ¬ ((((k + 3 * ((k + 1) / 4)) + 1) + 1) + 1) % 7 < 4 := by omega
        have hn3 : ¬ (((((k + 3 * ((k + 1) / 4)) + 1) + 1) + 1) + 1) % 7 < 4 := by omega
        have step1 : Nat.count (fun j : ℕ => (j + 1) % 7 < 4) ((k + 3 * ((k + 1) / 4)) + 1) = k + 1 := by
          rw [Nat.count_succ, ih, if_pos (hqg k)]
        have step2 : Nat.count (fun j : ℕ => (j + 1) % 7 < 4) (((k + 3 * ((k + 1) / 4)) + 1) + 1) = k + 1 := by
          rw [Nat.count_succ, step1, if_neg hn1, add_zero]
        have step3 : Nat.count (fun j : ℕ => (j + 1) % 7 < 4) ((((k + 3 * ((k + 1) / 4)) + 1) + 1) + 1) = k + 1 := by
          rw [Nat.count_succ, step2, if_neg hn2, add_zero]
        have step4 : Nat.count (fun j : ℕ => (j + 1) % 7 < 4) (((((k + 3 * ((k + 1) / 4)) + 1) + 1) + 1) + 1) = k + 1 := by
          rw [Nat.count_succ, step3, if_neg hn3, add_zero]
        have hdelta : (k + 1) + 3 * (((k + 1) + 1) / 4) = ((((k + 3 * ((k + 1) / 4)) + 1) + 1) + 1) + 1 := by omega
        rw [hdelta]
        exact step4
      · have hdelta : (k + 1) + 3 * (((k + 1) + 1) / 4) = (k + 3 * ((k + 1) / 4)) + 1 := by omega
        rw [hdelta, Nat.count_succ, ih, if_pos (hqg k)]
  have hnth_g : ∀ k : ℕ, Nat.nth (fun j : ℕ => (j + 1) % 7 < 4) k = k + 3 * ((k + 1) / 4) := by
    intro k
    have h := Nat.nth_count (p := fun j : ℕ => (j + 1) % 7 < 4) (hqg k)
    rw [hcount k] at h
    exact h
  have hR : ∀ m : ℕ, P18291416891113894150.a m = ((m + 3 * ((m + 1) / 4) : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> norm_num [P18291416891113894150.a, SequenceMachineLib.rec_of_lt]
      · push_neg at hm
        have hrec : P18291416891113894150.a m = P18291416891113894150.a (m - 1) + P18291416891113894150.a (m - 4) - P18291416891113894150.a (m - 5) := by
          simp only [P18291416891113894150.a]
          rw [SequenceMachineLib.rec_of_le _ _ (by simp; omega)]
          simp [show m - 1 < m by omega, show m - 4 < m by omega, show m - 5 < m by omega]
        rw [hrec, ih (m - 1) (by omega), ih (m - 4) (by omega), ih (m - 5) (by omega)]
        omega
  simp only [P12253765125813486423.a, A047279, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [SequenceMachineLib.nth_eq, hnth_nat _ _ n hiff, hnth_g n, hR n]
