import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*comp[6*n]-n` -/
theorem A047305.P9320172240098266335.correct : A047305.P9320172240098266335.Spec := by
  intro n
  classical
  have hnum1 : ([2, 1, 1, 1, 1, 1] : List ℤ).getD 1 0 = 1 := rfl
  have hnum2 : ([2, 1, 1, 1, 1, 1] : List ℤ).getD 2 0 = 1 := rfl
  have hnum3 : ([2, 1, 1, 1, 1, 1] : List ℤ).getD 3 0 = 1 := rfl
  have hnum4 : ([2, 1, 1, 1, 1, 1] : List ℤ).getD 4 0 = 1 := rfl
  have hnum5 : ([2, 1, 1, 1, 1, 1] : List ℤ).getD 5 0 = 1 := rfl
  have hden1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hden2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have hden3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
  have hden4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
  have hden5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
  have hden6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
  have hg0 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 2 := by
    rw [SequenceMachineLib.ogf_zero]
    rfl
  have hg1 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 3 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, SequenceMachineLib.ogf_succ]
    norm_num [Finset.sum_range_succ, hg0, hnum1, hden1]
  have hg2 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, SequenceMachineLib.ogf_succ]
    norm_num [Finset.sum_range_succ, hg0, hg1, hnum2, hden1, hden2]
  have hg3 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, SequenceMachineLib.ogf_succ]
    norm_num [Finset.sum_range_succ, hg0, hg1, hg2, hnum3, hden1, hden2, hden3]
  have hg4 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, SequenceMachineLib.ogf_succ]
    norm_num [Finset.sum_range_succ, hg0, hg1, hg2, hg3, hnum4, hden1, hden2, hden3, hden4]
  have hg5 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 9 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, SequenceMachineLib.ogf_succ]
    norm_num [Finset.sum_range_succ, hg0, hg1, hg2, hg3, hg4, hnum5, hden1, hden2, hden3, hden4, hden5]
  have hogf : ∀ m : ℕ, SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m =
      (m : ℤ) + 2 * ((m / 5 : ℕ) : ℤ) + 2 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m IH
    by_cases hm : m < 6
    · interval_cases m <;> norm_num [hg0, hg1, hg2, hg3, hg4, hg5]
    · have hm6 : 6 ≤ m := by omega
      have hrec : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m =
          SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 1) +
          SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 5) -
          SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 6) := by
        have h := SequenceMachineLib.ogf_eq_lags [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m
          (by show 6 ≤ m; omega) (by show 7 ≤ m + 1; omega)
        have hlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 6 := rfl
        rw [h]
        simp only [hlen, Finset.sum_range_succ, Finset.sum_range_zero,
          hden1, hden2, hden3, hden4, hden5, hden6]
        ring
      rw [hrec, IH (m - 1) (by omega), IH (m - 5) (by omega), IH (m - 6) (by omega)]
      omega
  have hf1 : ∀ j : ℕ, P9320172240098266335.f1 j = 6 * j := by
    intro j
    simp only [P9320172240098266335.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P9320172240098266335.f1 j ≠ x) ↔ x % 6 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h (x / 6)
      rw [hf1]
      omega
    · intro hx j
      rw [hf1]
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P9320172240098266335.f1 j ≠ x) m = m - (m + 5) / 6 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 0
      · have hpm : ¬ ∀ j, P9320172240098266335.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P9320172240098266335.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P9320172240098266335.f1 j ≠ n + n / 5 + 1 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P9320172240098266335.f1 j ≠ x)
      (n + n / 5 + 1) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P9320172240098266335.f1 j ≠ x) n =
      n + n / 5 + 1 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P9320172240098266335.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have ha : P9320172240098266335.a n =
      (n : ℤ) + 2 * ((n / 5 : ℕ) : ℤ) + 2 := by
    simp only [P9320172240098266335.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth]
    push_cast
    ring
  have hRHS : A047305 (n + 1) =
      SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := rfl
  rw [ha, hRHS, hogf n]
