import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[gcd(n, val(n+2, 7))]` -/
theorem A047303.P1437863175546153611.correct : A047303.P1437863175546153611.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 7 ∣ l → SequenceMachineLib.valuation l 7 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_pos : ∀ l : ℕ, 0 < l → 7 ∣ l → 0 < SequenceMachineLib.valuation l 7 := by
    intro l hl0 hld
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hl0, hld⟩]
    omega
  have hv_le : ∀ l : ℕ, SequenceMachineLib.valuation l 7 ≤ l / 7 := by
    intro l
    induction l using Nat.strong_induction_on with
    | h l ih =>
      by_cases hcond : 2 ≤ 7 ∧ 0 < l ∧ 7 ∣ l
      · have h7l : 7 ≤ l := Nat.le_of_dvd hcond.2.1 hcond.2.2
        have hlt : l / 7 < l := by omega
        have hih := ih (l / 7) hlt
        unfold SequenceMachineLib.valuation
        rw [dif_pos hcond]
        omega
      · unfold SequenceMachineLib.valuation
        rw [dif_neg hcond]
        omega
  have hf1_le : ∀ j : ℕ, P1437863175546153611.f1 j ≤ j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have hv : SequenceMachineLib.valuation (0 + 2) 7 = 0 := hv0 (0 + 2) (by decide)
      simp [P1437863175546153611.f1, hv]
    · have hle : Nat.gcd j (SequenceMachineLib.valuation (j + 2) 7) ≤ j :=
        Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
      simpa [P1437863175546153611.f1] using hle
  have hf1_eq : ∀ j : ℕ, ¬ 7 ∣ j + 2 → P1437863175546153611.f1 j = j := by
    intro j hj
    have hv : SequenceMachineLib.valuation (j + 2) 7 = 0 := hv0 (j + 2) hj
    simp [P1437863175546153611.f1, hv]
  have hP : ∀ j : ℕ, (∀ l < j, P1437863175546153611.f1 l < P1437863175546153611.f1 j) ↔ j % 7 ≠ 5 := by
    intro j
    constructor
    · intro hrec hbad
      have hdvd : 7 ∣ j + 2 := Nat.dvd_of_mod_eq_zero (by omega)
      have hjge : 5 ≤ j := by omega
      have hnot : ¬ 7 ∣ (j - 1) + 2 := by
        intro hd
        have hm : ((j - 1) + 2) % 7 = 0 := by omega
        omega
      have hpre : P1437863175546153611.f1 (j - 1) = j - 1 := hf1_eq (j - 1) hnot
      have hvpos : 0 < SequenceMachineLib.valuation (j + 2) 7 := hv_pos (j + 2) (by omega) hdvd
      have hf_le_v : P1437863175546153611.f1 j ≤ SequenceMachineLib.valuation (j + 2) 7 := by
        simp only [P1437863175546153611.f1, SequenceMachineLib.memo_apply]
        exact Nat.le_of_dvd hvpos (Nat.gcd_dvd_right _ _)
      have hle := hv_le (j + 2)
      have hfbound : P1437863175546153611.f1 j ≤ j - 1 := by omega
      have hlt := hrec (j - 1) (by omega)
      omega
    · intro hgood l hl
      have hnotdvd : ¬ 7 ∣ j + 2 := by
        intro hd
        have hm : (j + 2) % 7 = 0 := by omega
        omega
      have hfj : P1437863175546153611.f1 j = j := hf1_eq j hnotdvd
      rw [hfj]
      have hle := hf1_le l
      omega
  have hcountP : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P1437863175546153611.f1 l < P1437863175546153611.f1 j) m = m - (m + 1) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 7 ≠ 5 := (hP m).mp hif
        omega
      · have hmbad : m % 7 = 5 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hrec_eq : ∀ k : ℕ, P14416991591289247689.a k = ((k + (k + 1) / 6 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 7
      · interval_cases k <;> simp [P14416991591289247689.a, SequenceMachineLib.rec_of_lt]
      · have hk7 : 7 ≤ k := by omega
        have hlen : ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length ≤ k := by
          show 7 ≤ k
          omega
        have ha := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) hlen
        have ha' : P14416991591289247689.a k =
            (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) k
              (fun i => if i < k then SequenceMachineLib.rec ([0, 1, 2, 3, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) i else 0) := ha
        have e1 : SequenceMachineLib.rec ([0, 1, 2, 3, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (k - 1) = (((k - 1) + ((k - 1) + 1) / 6 : ℕ) : ℤ) := ih (k - 1) (by omega)
        have e6 : SequenceMachineLib.rec ([0, 1, 2, 3, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (k - 6) = (((k - 6) + ((k - 6) + 1) / 6 : ℕ) : ℤ) := ih (k - 6) (by omega)
        have e7 : SequenceMachineLib.rec ([0, 1, 2, 3, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (k - 7) = (((k - 7) + ((k - 7) + 1) / 6 : ℕ) : ℤ) := ih (k - 7) (by omega)
        have h1 : k - 1 < k := by omega
        have h6 : k - 6 < k := by omega
        have h7 : k - 7 < k := by omega
        rw [ha']
        simp only [if_pos h1, if_pos h6, if_pos h7, e1, e6, e7]
        omega
  have hm_good_mod : (n + (n + 1) / 6) % 7 ≠ 5 := by omega
  have hm_notdvd : ¬ 7 ∣ (n + (n + 1) / 6) + 2 := by
    intro hd
    have hm : ((n + (n + 1) / 6) + 2) % 7 = 0 := by omega
    omega
  have hcount_n : Nat.count (fun j => ∀ l < j, P1437863175546153611.f1 l < P1437863175546153611.f1 j) (n + (n + 1) / 6) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => ∀ l < j, P1437863175546153611.f1 l < P1437863175546153611.f1 j) n = n + (n + 1) / 6 := by
    have hnth_count : Nat.nth (fun j => ∀ l < j, P1437863175546153611.f1 l < P1437863175546153611.f1 j) (Nat.count (fun j => ∀ l < j, P1437863175546153611.f1 l < P1437863175546153611.f1 j) (n + (n + 1) / 6)) = n + (n + 1) / 6 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hf_m : P1437863175546153611.f1 (n + (n + 1) / 6) = n + (n + 1) / 6 := hf1_eq _ hm_notdvd
  simp only [P1437863175546153611.a, A047303, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hf_m, hrec_eq n]
