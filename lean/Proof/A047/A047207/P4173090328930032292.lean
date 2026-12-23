import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-val(n+3, 5)]` -/
theorem A047207.P4173090328930032292.correct : A047207.P4173090328930032292.Spec := by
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
  have hf1_le : ∀ j : ℕ, P4173090328930032292.f1 j ≤ (j : ℤ) := by
    intro j
    simp only [P4173090328930032292.f1, SequenceMachineLib.memo_apply]
    omega
  have hf1_eq : ∀ j : ℕ, ¬ 5 ∣ j + 3 → P4173090328930032292.f1 j = (j : ℤ) := by
    intro j hj
    have hv : SequenceMachineLib.valuation (j + 3) 5 = 0 := hv0 (j + 3) hj
    simp [P4173090328930032292.f1, hv]
  have hP : ∀ j : ℕ, (∀ l < j, P4173090328930032292.f1 l < P4173090328930032292.f1 j) ↔ j % 5 ≠ 2 := by
    intro j
    constructor
    · intro hrec hbad
      have hdvd : 5 ∣ j + 3 := Nat.dvd_of_mod_eq_zero (by omega)
      have hjge : 2 ≤ j := by omega
      have hnot : ¬ 5 ∣ (j - 1) + 3 := by
        intro hd
        have hm1 : ((j - 1) + 3) % 5 = 0 := by omega
        omega
      have hpre : P4173090328930032292.f1 (j - 1) = ((j - 1 : ℕ) : ℤ) := hf1_eq (j - 1) hnot
      have hvpos : 0 < SequenceMachineLib.valuation (j + 3) 5 := hv_pos (j + 3) (by omega) hdvd
      have hfj : P4173090328930032292.f1 j = (j : ℤ) - (SequenceMachineLib.valuation (j + 3) 5 : ℤ) := by
        simp [P4173090328930032292.f1]
      have hlt := hrec (j - 1) (by omega)
      rw [hpre, hfj] at hlt
      omega
    · intro hgood l hl
      have hnotdvd : ¬ 5 ∣ j + 3 := by
        intro hd
        have hm : (j + 3) % 5 = 0 := by omega
        omega
      have hfj : P4173090328930032292.f1 j = (j : ℤ) := hf1_eq j hnotdvd
      rw [hfj]
      have hle := hf1_le l
      omega
  have hcountP : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P4173090328930032292.f1 l < P4173090328930032292.f1 j) m = m - (m + 2) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 5 ≠ 2 := (hP m).mp hif
        omega
      · have hmbad : m % 5 = 2 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hm_good_mod : (n + (n + 2) / 4) % 5 ≠ 2 := by omega
  have hm_notdvd : ¬ 5 ∣ (n + (n + 2) / 4) + 3 := by
    intro hd
    have hm : ((n + (n + 2) / 4) + 3) % 5 = 0 := by omega
    omega
  have hcount_n : Nat.count (fun j => ∀ l < j, P4173090328930032292.f1 l < P4173090328930032292.f1 j) (n + (n + 2) / 4) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => ∀ l < j, P4173090328930032292.f1 l < P4173090328930032292.f1 j) n = n + (n + 2) / 4 := by
    have hnth_count : Nat.nth (fun j => ∀ l < j, P4173090328930032292.f1 l < P4173090328930032292.f1 j) (Nat.count (fun j => ∀ l < j, P4173090328930032292.f1 l < P4173090328930032292.f1 j) (n + (n + 2) / 4)) = n + (n + 2) / 4 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hf_m : P4173090328930032292.f1 (n + (n + 2) / 4) = ((n + (n + 2) / 4 : ℕ) : ℤ) := hf1_eq _ hm_notdvd
  have hR_all : ∀ k : ℕ, A047207.P5182596554560112218.a k = ((k + (k + 2) / 4 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 5
    · interval_cases k
      · have h_eq := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 0 < ([0, 1, 3, 4, 5] : List ℤ).length by norm_num)
        simp [A047207.P5182596554560112218.a, h_eq]
      · have h_eq := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 1 < ([0, 1, 3, 4, 5] : List ℤ).length by norm_num)
        simp [A047207.P5182596554560112218.a, h_eq]
      · have h_eq := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 2 < ([0, 1, 3, 4, 5] : List ℤ).length by norm_num)
        simp [A047207.P5182596554560112218.a, h_eq]
      · have h_eq := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 3 < ([0, 1, 3, 4, 5] : List ℤ).length by norm_num)
        simp [A047207.P5182596554560112218.a, h_eq]
      · have h_eq := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 4 < ([0, 1, 3, 4, 5] : List ℤ).length by norm_num)
        simp [A047207.P5182596554560112218.a, h_eq]
    · push_neg at hk
      have h_eq : A047207.P5182596554560112218.a k = A047207.P5182596554560112218.a (k - 1) + A047207.P5182596554560112218.a (k - 4) - A047207.P5182596554560112218.a (k - 5) := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hk
        simp only [A047207.P5182596554560112218.a]
        rw [h]
        simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega]
      have ih1 := ih (k - 1) (by omega)
      have ih4 := ih (k - 4) (by omega)
      have ih5 := ih (k - 5) (by omega)
      rw [h_eq, ih1, ih4, ih5]
      omega
  have hL : P4173090328930032292.a n = ((n + (n + 2) / 4 : ℕ) : ℤ) := by
    simp only [P4173090328930032292.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnthP, hf_m]
  have hR : A047207 (n + 1) = ((n + (n + 2) / 4 : ℕ) : ℤ) := by
    simp only [A047207, Nat.add_sub_cancel]
    exact hR_all n
  rw [hL, hR]
