import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[val(n+2, 2), 2]+n` -/
theorem A047386.P7304537537648276296.correct : A047386.P7304537537648276296.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 2 ∣ l → SequenceMachineLib.valuation l 2 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_step : ∀ l : ℕ, 0 < l → 2 ∣ l →
      SequenceMachineLib.valuation l 2 = SequenceMachineLib.valuation (l / 2) 2 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hval : ∀ j : ℕ, SequenceMachineLib.valuation (j + 2) 2 < 2 ↔ ¬ 4 ∣ (j + 2) := by
    intro j
    constructor
    · intro hlt h4
      have hpos : 0 < j + 2 := by omega
      have h2 : 2 ∣ j + 2 := by omega
      have h2' : 2 ∣ (j + 2) / 2 := by omega
      have hpos2 : 0 < (j + 2) / 2 := by omega
      rw [hv_step _ hpos h2, hv_step _ hpos2 h2'] at hlt
      omega
    · intro hnd
      by_cases h2 : 2 ∣ j + 2
      · have h2' : ¬ 2 ∣ (j + 2) / 2 := by omega
        rw [hv_step _ (by omega) h2, hv0 _ h2']
        omega
      · rw [hv0 _ h2]
        omega
  have hP : ∀ j : ℕ, (P7304537537648276296.f1 j < P7304537537648276296.f2 j) ↔ j % 4 ≠ 2 := by
    intro j
    have hf1 : P7304537537648276296.f1 j = SequenceMachineLib.valuation (j + 2) 2 := by
      simp [P7304537537648276296.f1]
    have hf2 : P7304537537648276296.f2 j = 2 := by
      simp [P7304537537648276296.f2]
    rw [hf1, hf2, hval j]
    omega
  have hcountP : ∀ m : ℕ,
      Nat.count (fun j => P7304537537648276296.f1 j < P7304537537648276296.f2 j) m =
        m - (m + 1) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hm : m % 4 ≠ 2 := (hP m).mp hif
        omega
      · have hm : m % 4 = 2 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hc_mod : (n + (n + 1) / 3) % 4 ≠ 2 := by omega
  have hcount_cand : Nat.count (fun j => P7304537537648276296.f1 j < P7304537537648276296.f2 j)
      (n + (n + 1) / 3) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => P7304537537648276296.f1 j < P7304537537648276296.f2 j) n =
      n + (n + 1) / 3 := by
    have hnth_count : Nat.nth (fun j => P7304537537648276296.f1 j < P7304537537648276296.f2 j)
        (Nat.count (fun j => P7304537537648276296.f1 j < P7304537537648276296.f2 j)
          (n + (n + 1) / 3)) = n + (n + 1) / 3 := by
      apply Nat.nth_count
      exact (hP _).mpr hc_mod
    rw [hcount_cand] at hnth_count
    exact hnth_count
  have hrec : ∀ m : ℕ, A047386.P2577178386288031813.a m =
      ((m + (m + 1) / 3 + m : ℕ) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · interval_cases m
      · have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
        simp only [A047386.P2577178386288031813.a]
        rw [h]
        decide
      · have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
        simp only [A047386.P2577178386288031813.a]
        rw [h]
        decide
      · have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
        simp only [A047386.P2577178386288031813.a]
        rw [h]
        decide
      · have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
        simp only [A047386.P2577178386288031813.a]
        rw [h]
        decide
    · push_neg at hm
      have ha_m : A047386.P2577178386288031813.a m =
          A047386.P2577178386288031813.a (m - 1) + A047386.P2577178386288031813.a (m - 3) -
            A047386.P2577178386288031813.a (m - 4) := by
        have hstep := SequenceMachineLib.rec_of_le ([0, 2, 5, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simpa using hm)
        simp only [A047386.P2577178386288031813.a]
        rw [hstep]
        simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
      rw [ha_m, ih (m - 1) (by omega), ih (m - 3) (by omega), ih (m - 4) (by omega)]
      push_cast
      omega
  simp only [P7304537537648276296.a, A047386, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hrec n]
