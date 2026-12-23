import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, comp[6*n])]-1` -/
theorem A047314.P7431026611612922356.correct : A047314.P7431026611612922356.Spec := by
  classical
  have hf2 : ∀ j, P7431026611612922356.f2 j = 6 * j := by
    intro j
    simp only [P7431026611612922356.f2, SequenceMachineLib.memo_apply]
  have hiff : ∀ x : ℕ, (∀ j, P7431026611612922356.f2 j ≠ x) ↔ x % 6 ≠ 0 := by
    intro x
    constructor
    · intro hx hx0
      apply hx (x / 6)
      rw [hf2]
      omega
    · intro hx j hj
      rw [hf2 j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P7431026611612922356.f2 j ≠ x) m = m - (m + 5) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 0
      · have hp : ¬ ∀ j, P7431026611612922356.f2 j ≠ m := fun h => (hiff m).mp h hm
        rw [ite_eq_right hp]
        omega
      · have hp : ∀ j, P7431026611612922356.f2 j ≠ m := (hiff m).mpr hm
        rw [ite_eq_left hp]
        omega
  have hnth : ∀ n : ℕ, Nat.nth (fun x : ℕ => ∀ j, P7431026611612922356.f2 j ≠ x) n = n + n / 5 + 1 := by
    intro n
    have hp_cand : ∀ j, P7431026611612922356.f2 j ≠ n + n / 5 + 1 :=
      (hiff (n + n / 5 + 1)).mpr (by omega)
    have hcount_cand : Nat.count (fun x : ℕ => ∀ j, P7431026611612922356.f2 j ≠ x) (n + n / 5 + 1) = n := by
      rw [hcount]
      omega
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P7431026611612922356.f2 j ≠ x) hp_cand
    rw [hcount_cand] at h
    exact h
  have hf1 : ∀ j, P7431026611612922356.f1 j = if j % 5 = 2 then 3 else 1 := by
    intro j
    simp only [P7431026611612922356.f1, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth j]
    have hcm : (j + j / 5 + 1) % 3 = (j % 5 + 1) % 3 := by omega
    have hr : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rw [Nat.gcd_rec, hcm]
    rcases hr with hr | hr | hr | hr | hr <;> rw [hr] <;> norm_num
  have hf10 : P7431026611612922356.f1 0 = 1 := by rw [hf1 0]; norm_num
  have hf11 : P7431026611612922356.f1 1 = 1 := by rw [hf1 1]; norm_num
  have hf12 : P7431026611612922356.f1 2 = 3 := by rw [hf1 2]; norm_num
  have hf13 : P7431026611612922356.f1 3 = 1 := by rw [hf1 3]; norm_num
  have hf14 : P7431026611612922356.f1 4 = 1 := by rw [hf1 4]; norm_num
  have hf15 : P7431026611612922356.f1 5 = 1 := by rw [hf1 5]; norm_num
  have ha0 : P7431026611612922356.a 0 = 0 := by
    simp only [P7431026611612922356.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hf10] <;> norm_num
  have ha1 : P7431026611612922356.a 1 = 1 := by
    simp only [P7431026611612922356.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hf10, hf11] <;> norm_num
  have ha2 : P7431026611612922356.a 2 = 4 := by
    simp only [P7431026611612922356.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hf10, hf11, hf12] <;> norm_num
  have ha3 : P7431026611612922356.a 3 = 5 := by
    simp only [P7431026611612922356.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hf10, hf11, hf12, hf13] <;> norm_num
  have ha4 : P7431026611612922356.a 4 = 6 := by
    simp only [P7431026611612922356.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hf10, hf11, hf12, hf13, hf14] <;> norm_num
  have ha5 : P7431026611612922356.a 5 = 7 := by
    simp only [P7431026611612922356.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hf10, hf11, hf12, hf13, hf14, hf15] <;> norm_num
  have hb0 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero] <;> decide
  have hb1 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hb0] <;> decide
  have hb2 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hb0, hb1] <;> decide
  have hb3 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hb0, hb1, hb2] <;> decide
  have hb4 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hb0, hb1, hb2, hb3] <;> decide
  have hb5 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hb0, hb1, hb2, hb3, hb4] <;> decide
  have hdiff : ∀ k : ℕ, P7431026611612922356.a (k + 1) - P7431026611612922356.a k = (P7431026611612922356.f1 (k + 1) : ℤ) := by
    intro k
    simp only [P7431026611612922356.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    push_cast
    ring
  have key : ∀ n : ℕ, P7431026611612922356.a n = SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> simp only [ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]
      · have hogf_rec : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
            SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
            SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
            SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
          have hlag := SequenceMachineLib.ogf_eq_lags [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by simp; omega) (by simp; omega)
          rw [hlag]
          simp [Finset.sum_range_succ] <;> ring
        have hfn : P7431026611612922356.f1 n = P7431026611612922356.f1 (n - 5) := by
          rw [hf1 n, hf1 (n - 5)]
          have hmod : n % 5 = (n - 5) % 5 := by omega
          rw [hmod]
        have hd1 : P7431026611612922356.a n - P7431026611612922356.a (n - 1) = (P7431026611612922356.f1 n : ℤ) := by
          have h := hdiff (n - 1)
          have e : n - 1 + 1 = n := by omega
          rw [e] at h
          exact h
        have hd2 : P7431026611612922356.a (n - 5) - P7431026611612922356.a (n - 6) = (P7431026611612922356.f1 (n - 5) : ℤ) := by
          have h := hdiff (n - 6)
          have e : n - 6 + 1 = n - 5 := by omega
          rw [e] at h
          exact h
        have ha_rec : P7431026611612922356.a n =
            P7431026611612922356.a (n - 1) + P7431026611612922356.a (n - 5) - P7431026611612922356.a (n - 6) := by
          have hfnz : (P7431026611612922356.f1 n : ℤ) = (P7431026611612922356.f1 (n - 5) : ℤ) := by
            exact_mod_cast hfn
          omega
        have h1 := ih (n - 1) (by omega)
        have h5 := ih (n - 5) (by omega)
        have h6 := ih (n - 6) (by omega)
        omega
  intro n
  have hA : A047314 (n + 1) = SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := rfl
  rw [hA]
  exact key n
