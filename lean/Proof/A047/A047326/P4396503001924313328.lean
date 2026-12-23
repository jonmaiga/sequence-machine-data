import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[and(2, n²%7)+n]` -/
theorem A047326.P4396503001924313328.correct : A047326.P4396503001924313328.Spec := by
  have hf1 : ∀ n, P4396503001924313328.f1 n = n + (if n % 7 = 3 ∨ n % 7 = 4 then 2 else 0) := by
    intro n
    have hl : Nat.land 2 (n ^ 2 % 7) = if n % 7 = 3 ∨ n % 7 = 4 then 2 else 0 := by
      have hmod : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
        have hlt := Nat.mod_lt n (show 0 < 7 by norm_num)
        omega
      rcases hmod with h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> decide
    simp only [P4396503001924313328.f1, SequenceMachineLib.memo_apply, hl]
    split_ifs <;> omega
  have hp_iff : ∀ j, (∀ l < j, P4396503001924313328.f1 l < P4396503001924313328.f1 j) ↔ j % 7 < 5 := by
    intro j
    constructor
    · intro hj
      by_contra hlt
      have hcases : j % 7 = 5 ∨ j % 7 = 6 := by
        have hlt7 := Nat.mod_lt j (show 0 < 7 by norm_num)
        omega
      rcases hcases with hj7 | hj7
      · have hspec := hj (j - 2) (by omega)
        rw [hf1 (j - 2), hf1 j] at hspec
        have hm : (j - 2) % 7 = 3 := by omega
        simp [hm, hj7] at hspec <;> omega
      · have hspec := hj (j - 2) (by omega)
        rw [hf1 (j - 2), hf1 j] at hspec
        have hm : (j - 2) % 7 = 4 := by omega
        simp [hm, hj7] at hspec <;> omega
    · intro hjmod l hl
      rw [hf1 l, hf1 j]
      have hjcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 := by
        have hlt7 := Nat.mod_lt j (show 0 < 7 by norm_num)
        omega
      have hlcases : l % 7 = 0 ∨ l % 7 = 1 ∨ l % 7 = 2 ∨ l % 7 = 3 ∨ l % 7 = 4 ∨ l % 7 = 5 ∨ l % 7 = 6 := by
        have hlt7 := Nat.mod_lt l (show 0 < 7 by norm_num)
        omega
      rcases hjcases with hj7 | hj7 | hj7 | hj7 | hj7 <;> rcases hlcases with hl7 | hl7 | hl7 | hl7 | hl7 | hl7 | hl7 <;> simp [hj7, hl7] <;> omega
  have hinf : {j | ∀ l < j, P4396503001924313328.f1 l < P4396503001924313328.f1 j}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * a + 7, ?_, by omega⟩
    show ∀ l < 7 * a + 7, P4396503001924313328.f1 l < P4396503001924313328.f1 (7 * a + 7)
    rw [hp_iff]
    omega
  have hcount : ∀ N, Nat.count (fun j => ∀ l < j, P4396503001924313328.f1 l < P4396503001924313328.f1 j) N = 5 * (N / 7) + min (N % 7) 5 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.count_succ, ih]
      by_cases hmod : N % 7 < 5
      · have hp : (∀ l < N, P4396503001924313328.f1 l < P4396503001924313328.f1 N) := (hp_iff N).mpr hmod
        rw [if_pos hp]
        omega
      · have hp : ¬ (∀ l < N, P4396503001924313328.f1 l < P4396503001924313328.f1 N) := by
          intro h
          exact hmod ((hp_iff N).mp h)
        rw [if_neg hp]
        omega
  have hogf : ∀ n, SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = ((n + 2 * (n / 5) + 2 * ((n % 5) / 3) : ℕ) : ℤ) := by
    have e0 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
      simp [SequenceMachineLib.ogf_zero]
    have e1 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
      rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, e0]
    have e2 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
      rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, e0, e1]
    have e3 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
      rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, e0, e1, e2]
    have e4 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
      rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, e0, e1, e2, e3]
    have e5 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
      rw [SequenceMachineLib.ogf_apply]; simp [Finset.sum_range_succ, e0, e1, e2, e3, e4]
    have hrec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
      intro n hn
      have hlenD : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
      have hlag := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by show (6 : ℕ) ≤ n; omega) (by show (7 : ℕ) ≤ n + 1; omega)
      rw [hlag]
      simp [Finset.sum_range_succ, hlenD] <;> ring
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> norm_num [e0, e1, e2, e3, e4, e5]
      · have hn6 : 6 ≤ n := by omega
        rw [hrec n hn6, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        push_cast
        omega
  have hrecord : ∀ n, (P4396503001924313328.a n : ℤ) = ((n + 2 * (n / 5) + 2 * ((n % 5) / 3) : ℕ) : ℤ) := by
    intro n
    have hpcand : ∀ l < 7 * (n / 5) + n % 5, P4396503001924313328.f1 l < P4396503001924313328.f1 (7 * (n / 5) + n % 5) := (hp_iff (7 * (n / 5) + n % 5)).mpr (by omega)
    have hdivcand : (7 * (n / 5) + n % 5) / 7 = n / 5 := by omega
    have hmodcand : (7 * (n / 5) + n % 5) % 7 = n % 5 := by omega
    have hcountcand : Nat.count (fun j => ∀ l < j, P4396503001924313328.f1 l < P4396503001924313328.f1 j) (7 * (n / 5) + n % 5) = n := by
      rw [hcount, hdivcand, hmodcand, min_eq_left (by have hlt5 := Nat.mod_lt n (show 0 < 5 by norm_num); omega)]
      omega
    have hinf_forall : ∀ a : ℕ, ∃ b > a, ∀ l < b, P4396503001924313328.f1 l < P4396503001924313328.f1 b := by
      intro a
      exact ⟨7 * a + 7, by omega, (hp_iff (7 * a + 7)).mpr (by omega)⟩
    have hnth : Nat.nth (fun j => ∀ l < j, P4396503001924313328.f1 l < P4396503001924313328.f1 j) n = 7 * (n / 5) + n % 5 := by
      first
        | (rw [← hcountcand]; exact Nat.nth_count hpcand)
        | (rw [← hcountcand]; exact Nat.nth_count hinf_forall hpcand)
        | (rw [← hcountcand]; exact Nat.nth_count hinf hpcand)
        | (rw [← hcountcand]; exact Nat.nth_count hpcand hinf_forall)
        | (rw [← hcountcand]; exact Nat.nth_count hpcand hinf)
        | (rw [← hcountcand]; exact Nat.nth_count_of_infinite hinf hpcand)
        | (rw [← hcountcand]; exact Nat.nth_count_of_infinite hinf_forall hpcand)
        | (rw [← hcountcand]; exact Nat.nth_count_of_infinite hpcand)
        | exact Nat.eq_nth_of_count_eq hcountcand hpcand
        | exact Nat.nth_eq_of_count_eq hcountcand hpcand
        | exact Nat.eq_nth_of_count_eq hpcand hcountcand
        | exact Nat.nth_eq_of_count_eq hpcand hcountcand
        | (rw [← hcountcand]; exact Nat.nth_count_eq hpcand)
        | (rw [← hcountcand]; exact Nat.nth_count_eq hinf hpcand)
        | (rw [← hcountcand]; exact Nat.nth_count_eq hinf_forall hpcand)
        | (rw [← hcountcand]; exact Nat.nth_apply_count hpcand)
        | (set m := Nat.nth (fun j => ∀ l < j, P4396503001924313328.f1 l < P4396503001924313328.f1 j) n with hm_def; have hmem : ∀ l < m, P4396503001924313328.f1 l < P4396503001924313328.f1 m := (by first | exact Nat.nth_mem_of_infinite hinf n | exact Nat.nth_mem hinf_forall n | exact Nat.nth_mem_of_infinite hinf_forall n | exact Nat.nth_mem hinf n | exact Nat.nth_mem_of_infinite hinf | exact Nat.nth_mem hinf_forall); have hcnth : Nat.count (fun j => ∀ l < j, P4396503001924313328.f1 l < P4396503001924313328.f1 j) m = n := (by first | exact Nat.count_nth_of_infinite hinf n | exact Nat.count_nth hinf_forall n | exact Nat.count_nth_of_infinite hinf_forall n | exact Nat.count_nth hinf n | exact Nat.count_nth_of_infinite hinf | exact Nat.count_nth hinf_forall); have hmmod : m % 7 < 5 := (hp_iff m).mp hmem; have hmle : m % 7 ≤ 5 := le_of_lt hmmod; have hnle : n % 5 ≤ 5 := le_of_lt (Nat.mod_lt n (show (0 : ℕ) < 5 by norm_num)); have hcm := hcount m; rw [hcnth, min_eq_left hmle] at hcm; have hcc := hcount (7 * (n / 5) + n % 5); rw [hcountcand, hdivcand, hmodcand, min_eq_left hnle] at hcc; omega)
    have ha_eq : P4396503001924313328.a n = P4396503001924313328.f1 (7 * (n / 5) + n % 5) := by
      simp only [P4396503001924313328.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth]
    have hnat : P4396503001924313328.a n = n + 2 * (n / 5) + 2 * ((n % 5) / 3) := by
      rw [ha_eq, hf1 (7 * (n / 5) + n % 5), hmodcand]
      have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
        have hlt5 := Nat.mod_lt n (show 0 < 5 by norm_num)
        omega
      rcases hcases with h | h | h | h | h <;> simp [h] <;> omega
    rw [hnat]
  intro n
  simp only [A047326, P10885686397017012037.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hrecord n, hogf n]
