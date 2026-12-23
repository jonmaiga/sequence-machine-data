import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[val(n+2, 6), n%3]` -/
theorem A047268.P1106068675055088580.correct : A047268.P1106068675055088580.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 6 ∣ l → SequenceMachineLib.valuation l 6 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_step : ∀ l : ℕ, 0 < l → 6 ∣ l →
      SequenceMachineLib.valuation l 6 = SequenceMachineLib.valuation (l / 6) 6 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hP : ∀ j : ℕ, (P1106068675055088580.f1 j < P1106068675055088580.f2 j) ↔
      j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 5 := by
    intro j
    have hf1 : P1106068675055088580.f1 j = SequenceMachineLib.valuation (j + 2) 6 := by
      simp [P1106068675055088580.f1]
    have hf2 : P1106068675055088580.f2 j = j % 3 := by
      simp [P1106068675055088580.f2]
    rw [hf1, hf2]
    constructor
    · intro hlt
      by_contra hbad
      have hcases : j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4 := by omega
      rcases hcases with hc | hc | hc
      · have hj3 : j % 3 = 0 := by omega
        omega
      · have hj3 : j % 3 = 0 := by omega
        omega
      · have h6 : 6 ∣ j + 2 := by omega
        have hge : 1 ≤ SequenceMachineLib.valuation (j + 2) 6 := by
          rw [hv_step _ (by omega) h6]
          omega
        have hj3 : j % 3 = 1 := by omega
        omega
    · intro hgood
      have hnot : ¬ 6 ∣ j + 2 := by omega
      rw [hv0 _ hnot]
      omega
  have hcountP : ∀ m : ℕ,
      Nat.count (fun j => P1106068675055088580.f1 j < P1106068675055088580.f2 j) m =
        m - (m + 2) / 3 - (m + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 5 := (hP m).mp hif
        omega
      · have hmbad : ¬ (m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 5) := by
          intro hdis
          exact hif ((hP m).mpr hdis)
        omega
  have hnthP : ∀ n : ℕ,
      Nat.nth (fun j => P1106068675055088580.f1 j < P1106068675055088580.f2 j) n =
        2 * n + 1 - (if n % 3 = 1 then 1 else 0) := by
    intro n
    have hn3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    have hPN : P1106068675055088580.f1 (2 * n + 1 - (if n % 3 = 1 then 1 else 0)) <
        P1106068675055088580.f2 (2 * n + 1 - (if n % 3 = 1 then 1 else 0)) := by
      apply (hP _).mpr
      rcases hn3 with hcase | hcase | hcase
      · have e : (if n % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [hcase]
        rw [e]
        omega
      · have e : (if n % 3 = 1 then (1 : ℕ) else 0) = 1 := by simp [hcase]
        rw [e]
        omega
      · have e : (if n % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [hcase]
        rw [e]
        omega
    have hcountN : Nat.count (fun j => P1106068675055088580.f1 j < P1106068675055088580.f2 j)
        (2 * n + 1 - (if n % 3 = 1 then 1 else 0)) = n := by
      rw [hcountP]
      rcases hn3 with hcase | hcase | hcase
      · have e : (if n % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [hcase]
        rw [e]
        omega
      · have e : (if n % 3 = 1 then (1 : ℕ) else 0) = 1 := by simp [hcase]
        rw [e]
        omega
      · have e : (if n % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [hcase]
        rw [e]
        omega
    have hnth_count : Nat.nth (fun j => P1106068675055088580.f1 j < P1106068675055088580.f2 j)
        (Nat.count (fun j => P1106068675055088580.f1 j < P1106068675055088580.f2 j)
          (2 * n + 1 - (if n % 3 = 1 then 1 else 0))) =
        2 * n + 1 - (if n % 3 = 1 then 1 else 0) :=
      Nat.nth_count hPN
    rw [hcountN] at hnth_count
    exact hnth_count
  have hr0 : A047268.P1846918975062122750.a 0 = 1 := by
    simp [A047268.P1846918975062122750.a, SequenceMachineLib.rec_of_lt]
  have hr1 : A047268.P1846918975062122750.a 1 = 2 := by
    simp [A047268.P1846918975062122750.a, SequenceMachineLib.rec_of_lt]
  have hr2 : A047268.P1846918975062122750.a 2 = 5 := by
    simp [A047268.P1846918975062122750.a, SequenceMachineLib.rec_of_lt]
  have hr3 : A047268.P1846918975062122750.a 3 = 7 := by
    simp [A047268.P1846918975062122750.a, SequenceMachineLib.rec_of_lt]
  have hrec : ∀ m : ℕ, (((2 * m + 1 - (if m % 3 = 1 then 1 else 0) : ℕ)) : ℤ) =
      A047268.P1846918975062122750.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm4 : m < 4
    · interval_cases m <;> norm_num [hr0, hr1, hr2, hr3]
    · have hmge : 4 ≤ m := by omega
      have hstep : A047268.P1846918975062122750.a m =
          A047268.P1846918975062122750.a (m - 1) +
            A047268.P1846918975062122750.a (m - 3) -
            A047268.P1846918975062122750.a (m - 4) := by
        have hle : ([1, 2, 5, 7] : List ℤ).length ≤ m := hmge
        unfold A047268.P1846918975062122750.a
        rw [SequenceMachineLib.rec_of_le _ _ hle]
        dsimp only
        rw [if_pos (by omega : m - 1 < m), if_pos (by omega : m - 3 < m),
          if_pos (by omega : m - 4 < m)]
      rw [hstep, ← ih (m - 1) (by omega), ← ih (m - 3) (by omega),
        ← ih (m - 4) (by omega)]
      have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hm3 with hcase | hcase | hcase
      · have e0 : (if m % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [hcase]
        have h1 : (m - 1) % 3 = 2 := by omega
        have e1 : (if (m - 1) % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [h1]
        have h3 : (m - 3) % 3 = 0 := by omega
        have e3 : (if (m - 3) % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [h3]
        have h4 : (m - 4) % 3 = 2 := by omega
        have e4 : (if (m - 4) % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [h4]
        rw [e0, e1, e3, e4]
        omega
      · have e0 : (if m % 3 = 1 then (1 : ℕ) else 0) = 1 := by simp [hcase]
        have h1 : (m - 1) % 3 = 0 := by omega
        have e1 : (if (m - 1) % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [h1]
        have h3 : (m - 3) % 3 = 1 := by omega
        have e3 : (if (m - 3) % 3 = 1 then (1 : ℕ) else 0) = 1 := by simp [h3]
        have h4 : (m - 4) % 3 = 0 := by omega
        have e4 : (if (m - 4) % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [h4]
        rw [e0, e1, e3, e4]
        omega
      · have e0 : (if m % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [hcase]
        have h1 : (m - 1) % 3 = 1 := by omega
        have e1 : (if (m - 1) % 3 = 1 then (1 : ℕ) else 0) = 1 := by simp [h1]
        have h3 : (m - 3) % 3 = 2 := by omega
        have e3 : (if (m - 3) % 3 = 1 then (1 : ℕ) else 0) = 0 := by simp [h3]
        have h4 : (m - 4) % 3 = 1 := by omega
        have e4 : (if (m - 4) % 3 = 1 then (1 : ℕ) else 0) = 1 := by simp [h4]
        rw [e0, e1, e3, e4]
        omega
  simp only [P1106068675055088580.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, A047268, Nat.add_sub_cancel]
  rw [hnthP n]
  exact hrec n
