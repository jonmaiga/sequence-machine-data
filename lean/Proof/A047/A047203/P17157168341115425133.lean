import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-val(n+4, 5)]` -/
theorem A047203.P17157168341115425133.correct : A047203.P17157168341115425133.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 5 ∣ l → SequenceMachineLib.valuation l 5 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_pos : ∀ l : ℕ, 0 < l → 5 ∣ l → 0 < SequenceMachineLib.valuation l 5 := by
    intro l hl0 hld
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hl0, hld⟩]
    omega
  have hf1_le : ∀ j : ℕ, P17157168341115425133.f1 j ≤ (j : ℤ) := by
    intro j
    simp only [P17157168341115425133.f1, SequenceMachineLib.memo_apply]
    omega
  have hf1_eq : ∀ j : ℕ, ¬ 5 ∣ j + 4 → P17157168341115425133.f1 j = (j : ℤ) := by
    intro j hj
    have hv : SequenceMachineLib.valuation (j + 4) 5 = 0 := hv0 (j + 4) hj
    simp [P17157168341115425133.f1, hv]
  have hb : ∀ k : ℕ, A047203.P9378854928714187791.a k = ((k + (k + 3) / 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · have hrec := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hk
        have hk5 : A047203.P9378854928714187791.a k = SequenceMachineLib.rec ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k := rfl
        rw [hk5, hrec]
        interval_cases k <;> first | rfl | decide | norm_num
      · push_neg at hk
        have hstep : A047203.P9378854928714187791.a k = A047203.P9378854928714187791.a (k - 1) + A047203.P9378854928714187791.a (k - 4) - A047203.P9378854928714187791.a (k - 5) := by
          have hrec := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by simpa using hk)
          have h1 : k - 1 < k := by omega
          have h4 : k - 4 < k := by omega
          have h5 : k - 5 < k := by omega
          simpa [A047203.P9378854928714187791.a, h1, h4, h5] using hrec
        rw [hstep, ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega)]
        omega
  have hP : ∀ j : ℕ, (∀ l < j, P17157168341115425133.f1 l < P17157168341115425133.f1 j) ↔ j % 5 ≠ 1 := by
    intro j
    constructor
    · intro hrec hbad
      have hdvd : 5 ∣ j + 4 := Nat.dvd_of_mod_eq_zero (by omega)
      have hjge : 1 ≤ j := by omega
      have hnot : ¬ 5 ∣ (j - 1) + 4 := by
        intro hd
        have hm1 : ((j - 1) + 4) % 5 = 0 := by omega
        omega
      have hpre : P17157168341115425133.f1 (j - 1) = ((j - 1 : ℕ) : ℤ) := hf1_eq (j - 1) hnot
      have hvpos : 0 < SequenceMachineLib.valuation (j + 4) 5 := hv_pos (j + 4) (by omega) hdvd
      have hfj : P17157168341115425133.f1 j = (j : ℤ) - (SequenceMachineLib.valuation (j + 4) 5 : ℤ) := by
        simp [P17157168341115425133.f1]
      have hlt := hrec (j - 1) (by omega)
      rw [hpre, hfj] at hlt
      omega
    · intro hgood l hl
      have hnotdvd : ¬ 5 ∣ j + 4 := by
        intro hd
        have hm : (j + 4) % 5 = 0 := by omega
        omega
      have hfj : P17157168341115425133.f1 j = (j : ℤ) := hf1_eq j hnotdvd
      rw [hfj]
      have hle := hf1_le l
      omega
  have hcountP : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P17157168341115425133.f1 l < P17157168341115425133.f1 j) m = m - (m + 3) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 5 ≠ 1 := (hP m).mp hif
        omega
      · have hmbad : m % 5 = 1 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hm_good_mod : (n + (n + 3) / 4) % 5 ≠ 1 := by omega
  have hm_notdvd : ¬ 5 ∣ (n + (n + 3) / 4) + 4 := by
    intro hd
    have hm : ((n + (n + 3) / 4) + 4) % 5 = 0 := by omega
    omega
  have hcount_n : Nat.count (fun j => ∀ l < j, P17157168341115425133.f1 l < P17157168341115425133.f1 j) (n + (n + 3) / 4) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => ∀ l < j, P17157168341115425133.f1 l < P17157168341115425133.f1 j) n = n + (n + 3) / 4 := by
    have hnth_count : Nat.nth (fun j => ∀ l < j, P17157168341115425133.f1 l < P17157168341115425133.f1 j) (Nat.count (fun j => ∀ l < j, P17157168341115425133.f1 l < P17157168341115425133.f1 j) (n + (n + 3) / 4)) = n + (n + 3) / 4 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have ha_eq : P17157168341115425133.a n = ((n + (n + 3) / 4 : ℕ) : ℤ) := by
    simp only [P17157168341115425133.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnthP]
    exact hf1_eq _ hm_notdvd
  rw [ha_eq, show A047203 (n + 1) = A047203.P9378854928714187791.a n from rfl, hb n]
