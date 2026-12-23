import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047336(n+1), A008589(n)]` -/
theorem A047275.P450564032040962961.correct : A047275.P450564032040962961.Spec := by
  classical
  have hc_def : A047336.P15188184093084542706.a =
      SequenceMachineLib.rec [1, 6] (fun n a => a (n - 2) + 7) := rfl
  have hc0 : A047336.P15188184093084542706.a 0 = 1 := by
    rw [hc_def, SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < ([1, 6] : List ℕ).length by decide)]
    decide
  have hc1 : A047336.P15188184093084542706.a 1 = 6 := by
    rw [hc_def, SequenceMachineLib.rec_of_lt _ _
      (show (1 : ℕ) < ([1, 6] : List ℕ).length by decide)]
    decide
  have hc_step : ∀ m : ℕ, 2 ≤ m →
      A047336.P15188184093084542706.a m =
        A047336.P15188184093084542706.a (m - 2) + 7 := by
    intro m hm
    rw [hc_def, SequenceMachineLib.rec_of_le _ _
      (show ([1, 6] : List ℕ).length ≤ m by simpa using hm)]
    have hlt : m - 2 < m := by omega
    simp only [if_pos hlt]
  have hc_formula : ∀ j : ℕ, A047336.P15188184093084542706.a j =
      (if j % 2 = 0 then 1 + 7 * (j / 2) else 6 + 7 * (j / 2) : ℕ) := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j ih
    by_cases hj : j < 2
    · interval_cases j <;> simp only [hc0, hc1] <;> norm_num
    · have hm : 2 ≤ j := by omega
      rw [hc_step j hm, ih (j - 2) (by omega)]
      by_cases hpar : j % 2 = 0
      · have hpar2 : (j - 2) % 2 = 0 := by omega
        simp only [if_pos hpar2, if_pos hpar]
        omega
      · have hpar2 : ¬ (j - 2) % 2 = 0 := by omega
        simp only [if_neg hpar2, if_neg hpar]
        omega
  have hf1 : ∀ j : ℕ, A047275.P450564032040962961.f1 j =
      (((if j % 2 = 0 then 1 + 7 * (j / 2) else 6 + 7 * (j / 2) : ℕ)) : ℤ) := by
    intro j
    simp only [A047275.P450564032040962961.f1, A047336,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hc_formula j]
  have hf2 : ∀ j : ℕ, A047275.P450564032040962961.f2 j = 7 * (j : ℤ) := by
    intro j
    simp only [A047275.P450564032040962961.f2, A008589,
      A008589.P8963889148823201939.a, SequenceMachineLib.memo_apply]; push_cast; ring
  have hp_iff : ∀ x : ℕ,
      ((∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) ↔
        x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro h
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        have hjn : (if j % 2 = 0 then 1 + 7 * (j / 2) else 6 + 7 * (j / 2) : ℕ) = x := by
          exact_mod_cast hj
        by_cases hpar : j % 2 = 0
        · simp only [if_pos hpar] at hjn
          omega
        · simp only [if_neg hpar] at hjn
          omega
      · rw [hf2 j] at hj
        omega
    · intro h
      rcases h with h | h | h
      · right
        refine ⟨x / 7, ?_⟩
        rw [hf2]
        omega
      · left
        refine ⟨2 * (x / 7), ?_⟩
        rw [hf1]
        have hpar : (2 * (x / 7)) % 2 = 0 := by omega
        have hdiv : (2 * (x / 7)) / 2 = x / 7 := by omega
        simp only [if_pos hpar, hdiv]
        omega
      · left
        refine ⟨2 * (x / 7) + 1, ?_⟩
        rw [hf1]
        have hpar : ¬ (2 * (x / 7) + 1) % 2 = 0 := by omega
        have hdiv : (2 * (x / 7) + 1) / 2 = x / 7 := by omega
        simp only [if_neg hpar, hdiv]
        omega
  have hcount_formula : ∀ y : ℕ,
      Nat.count (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) y =
        3 * (y / 7) + (if y % 7 = 0 then 0 else if y % 7 = 1 then 1 else 2) := by
    intro y
    induction y with
    | zero => simp
    | succ y ih =>
        rw [Nat.count_succ, ih]
        by_cases h0 : y % 7 = 0
        · have hp : (∃ j, A047275.P450564032040962961.f1 j = (y : ℤ)) ∨
              ∃ j, A047275.P450564032040962961.f2 j = (y : ℤ) :=
            (hp_iff y).mpr (Or.inl h0)
          rw [if_pos hp]
          split_ifs <;> omega
        · by_cases h1 : y % 7 = 1
          · have hp : (∃ j, A047275.P450564032040962961.f1 j = (y : ℤ)) ∨
                ∃ j, A047275.P450564032040962961.f2 j = (y : ℤ) :=
              (hp_iff y).mpr (Or.inr (Or.inl h1))
            rw [if_pos hp]
            split_ifs <;> omega
          · by_cases h6 : y % 7 = 6
            · have hp : (∃ j, A047275.P450564032040962961.f1 j = (y : ℤ)) ∨
                  ∃ j, A047275.P450564032040962961.f2 j = (y : ℤ) :=
                (hp_iff y).mpr (Or.inr (Or.inr h6))
              rw [if_pos hp]
              split_ifs <;> omega
            · have hnot : ¬ ((∃ j, A047275.P450564032040962961.f1 j = (y : ℤ)) ∨
                  ∃ j, A047275.P450564032040962961.f2 j = (y : ℤ)) := by
                rw [hp_iff y]
                omega
              rw [if_neg hnot]
              split_ifs <;> omega
  have hb_def : A047275.P5945346147382635457.a =
      SequenceMachineLib.rec [0, 1, 6, 7]
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) := rfl
  have hb0 : A047275.P5945346147382635457.a 0 = 0 := by
    rw [hb_def, SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < ([0, 1, 6, 7] : List ℤ).length by decide)]
    decide
  have hb1 : A047275.P5945346147382635457.a 1 = 1 := by
    rw [hb_def, SequenceMachineLib.rec_of_lt _ _
      (show (1 : ℕ) < ([0, 1, 6, 7] : List ℤ).length by decide)]
    decide
  have hb2 : A047275.P5945346147382635457.a 2 = 6 := by
    rw [hb_def, SequenceMachineLib.rec_of_lt _ _
      (show (2 : ℕ) < ([0, 1, 6, 7] : List ℤ).length by decide)]
    decide
  have hb3 : A047275.P5945346147382635457.a 3 = 7 := by
    rw [hb_def, SequenceMachineLib.rec_of_lt _ _
      (show (3 : ℕ) < ([0, 1, 6, 7] : List ℤ).length by decide)]
    decide
  have hb_step : ∀ m : ℕ, 4 ≤ m →
      A047275.P5945346147382635457.a m =
        A047275.P5945346147382635457.a (m - 1) +
        A047275.P5945346147382635457.a (m - 3) -
        A047275.P5945346147382635457.a (m - 4) := by
    intro m hm
    rw [hb_def, SequenceMachineLib.rec_of_le _ _
      (show ([0, 1, 6, 7] : List ℤ).length ≤ m by simpa using hm)]
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    simp only [if_pos h1, if_pos h3, if_pos h4]
  have hb_formula : ∀ n : ℕ, A047275.P5945346147382635457.a n =
      (((7 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else 6)) : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;> simp only [hb0, hb1, hb2, hb3] <;> norm_num
    · have hm : 4 ≤ n := by omega
      rw [hb_step n hm, ih (n - 1) (by omega), ih (n - 3) (by omega),
        ih (n - 4) (by omega)]
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with hcase | hcase | hcase
      · have h1 : ¬ (n - 1) % 3 = 0 := by omega
        have h1' : ¬ (n - 1) % 3 = 1 := by omega
        have h3 : (n - 3) % 3 = 0 := by omega
        have h4 : ¬ (n - 4) % 3 = 0 := by omega
        have h4' : ¬ (n - 4) % 3 = 1 := by omega
        simp only [if_pos hcase, if_neg h1, if_neg h1', if_pos h3, if_neg h4, if_neg h4']
        push_cast
        omega
      · have h0 : ¬ n % 3 = 0 := by omega
        have h1 : (n - 1) % 3 = 0 := by omega
        have h3 : ¬ (n - 3) % 3 = 0 := by omega
        have h3' : (n - 3) % 3 = 1 := by omega
        have h4 : (n - 4) % 3 = 0 := by omega
        simp only [if_neg h0, if_pos hcase, if_pos h1, if_neg h3, if_pos h3', if_pos h4]
        push_cast
        omega
      · have h0 : ¬ n % 3 = 0 := by omega
        have h0' : ¬ n % 3 = 1 := by omega
        have h1 : ¬ (n - 1) % 3 = 0 := by omega
        have h1' : (n - 1) % 3 = 1 := by omega
        have h3 : ¬ (n - 3) % 3 = 0 := by omega
        have h3' : ¬ (n - 3) % 3 = 1 := by omega
        have h4 : ¬ (n - 4) % 3 = 0 := by omega
        have h4' : (n - 4) % 3 = 1 := by omega
        simp only [if_neg h0, if_neg h0', if_neg h1, if_pos h1', if_neg h3, if_neg h3',
          if_neg h4, if_pos h4']
        push_cast
        omega
  intro n
  have ha : A047275.P450564032040962961.a n =
      Nat.nth (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) n := by
    simp only [A047275.P450564032040962961.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hnth_of : ∀ v : ℕ,
      (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) v →
      Nat.count (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) v = n →
      Nat.nth (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) n = v := by
    intro v hpv hcountv
    have h := Nat.nth_count (p := fun x : ℕ =>
      (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
      ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) hpv
    rw [hcountv] at h
    exact h
  have htarget : A047275 (n + 1) =
      A047275.P5945346147382635457.a n := by
    simp [A047275]
  have hmodcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmodcases with hcase | hcase | hcase
  · have hpv : (∃ j, A047275.P450564032040962961.f1 j =
        (((7 * (n / 3)) : ℕ) : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j =
        (((7 * (n / 3)) : ℕ) : ℤ) :=
      (hp_iff _).mpr (Or.inl (by omega))
    have hcountv : Nat.count (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) (7 * (n / 3)) = n := by
      rw [hcount_formula]
      have hv : (7 * (n / 3)) % 7 = 0 := by omega
      simp only [if_pos hv]
      omega
    have hnth : Nat.nth (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) n = 7 * (n / 3) :=
      hnth_of _ hpv hcountv
    rw [ha, hnth, htarget, hb_formula n]
    simp only [if_pos hcase, add_zero]
  · have hpv : (∃ j, A047275.P450564032040962961.f1 j =
        (((7 * (n / 3) + 1) : ℕ) : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j =
        (((7 * (n / 3) + 1) : ℕ) : ℤ) :=
      (hp_iff _).mpr (Or.inr (Or.inl (by omega)))
    have hcountv : Nat.count (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) (7 * (n / 3) + 1) = n := by
      rw [hcount_formula]
      have hv0 : ¬ (7 * (n / 3) + 1) % 7 = 0 := by omega
      have hv1 : (7 * (n / 3) + 1) % 7 = 1 := by omega
      simp only [if_neg hv0, if_pos hv1]
      omega
    have hnth : Nat.nth (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) n = 7 * (n / 3) + 1 :=
      hnth_of _ hpv hcountv
    have hneg0 : ¬ n % 3 = 0 := by omega
    rw [ha, hnth, htarget, hb_formula n]
    simp only [if_neg hneg0, if_pos hcase]
  · have hpv : (∃ j, A047275.P450564032040962961.f1 j =
        (((7 * (n / 3) + 6) : ℕ) : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j =
        (((7 * (n / 3) + 6) : ℕ) : ℤ) :=
      (hp_iff _).mpr (Or.inr (Or.inr (by omega)))
    have hcountv : Nat.count (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) (7 * (n / 3) + 6) = n := by
      rw [hcount_formula]
      have hv0 : ¬ (7 * (n / 3) + 6) % 7 = 0 := by omega
      have hv1 : ¬ (7 * (n / 3) + 6) % 7 = 1 := by omega
      simp only [if_neg hv0, if_neg hv1]
      omega
    have hnth : Nat.nth (fun x : ℕ =>
        (∃ j, A047275.P450564032040962961.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P450564032040962961.f2 j = (x : ℤ)) n = 7 * (n / 3) + 6 :=
      hnth_of _ hpv hcountv
    have hneg0 : ¬ n % 3 = 0 := by omega
    have hneg1 : ¬ n % 3 = 1 := by omega
    rw [ha, hnth, htarget, hb_formula n]
    simp only [if_neg hneg0, if_neg hneg1]
