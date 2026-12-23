import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[gcd(n, val(n+2, 6))]` -/
theorem A047256.P10775991961304957851.correct : A047256.P10775991961304957851.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 6 ∣ l → SequenceMachineLib.valuation l 6 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_pos : ∀ l : ℕ, 0 < l → 6 ∣ l → 0 < SequenceMachineLib.valuation l 6 := by
    intro l hl0 hld
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hl0, hld⟩]
    omega
  have hv_le : ∀ l : ℕ, SequenceMachineLib.valuation l 6 ≤ l / 6 := by
    intro l
    induction l using Nat.strong_induction_on with
    | h l ih =>
      by_cases hcond : 2 ≤ 6 ∧ 0 < l ∧ 6 ∣ l
      · have h6l : 6 ≤ l := Nat.le_of_dvd hcond.2.1 hcond.2.2
        have hlt : l / 6 < l := by omega
        have hih := ih (l / 6) hlt
        unfold SequenceMachineLib.valuation
        rw [dif_pos hcond]
        omega
      · unfold SequenceMachineLib.valuation
        rw [dif_neg hcond]
        omega
  have hf1_le : ∀ j : ℕ, P10775991961304957851.f1 j ≤ j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hv : SequenceMachineLib.valuation 2 6 = 0 := hv0 2 (by decide)
      simp [P10775991961304957851.f1, hv]
    · have hle : Nat.gcd j (SequenceMachineLib.valuation (j + 2) 6) ≤ j :=
        Nat.le_of_dvd hjpos (Nat.gcd_dvd_left j _)
      simpa [P10775991961304957851.f1] using hle
  have hf1_eq : ∀ j : ℕ, ¬ 6 ∣ j + 2 → P10775991961304957851.f1 j = j := by
    intro j hj
    have hv : SequenceMachineLib.valuation (j + 2) 6 = 0 := hv0 (j + 2) hj
    simp [P10775991961304957851.f1, hv]
  have hP : ∀ j : ℕ, (∀ l < j, P10775991961304957851.f1 l < P10775991961304957851.f1 j) ↔ j % 6 ≠ 4 := by
    intro j
    constructor
    · intro hrec hbad
      have hdvd : 6 ∣ j + 2 := Nat.dvd_of_mod_eq_zero (by omega)
      have hjge : 4 ≤ j := by omega
      have hnot : ¬ 6 ∣ (j - 1) + 2 := by
        intro hd
        have hm1 : ((j - 1) + 2) % 6 = 0 := by omega
        omega
      have hpre : P10775991961304957851.f1 (j - 1) = j - 1 := hf1_eq (j - 1) hnot
      have hvpos : 0 < SequenceMachineLib.valuation (j + 2) 6 := hv_pos (j + 2) (by omega) hdvd
      have hf_le_v : P10775991961304957851.f1 j ≤ SequenceMachineLib.valuation (j + 2) 6 := by
        simp only [P10775991961304957851.f1, SequenceMachineLib.memo_apply]
        exact Nat.le_of_dvd hvpos (Nat.gcd_dvd_right j _)
      have hle := hv_le (j + 2)
      have hfbound : P10775991961304957851.f1 j ≤ j - 1 := by omega
      have hlt := hrec (j - 1) (by omega)
      omega
    · intro hgood l hl
      have hnotdvd : ¬ 6 ∣ j + 2 := by
        intro hd
        have hm : (j + 2) % 6 = 0 := by omega
        omega
      have hfj : P10775991961304957851.f1 j = j := hf1_eq j hnotdvd
      rw [hfj]
      have hle := hf1_le l
      omega
  have hcountP : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P10775991961304957851.f1 l < P10775991961304957851.f1 j) m = m - (m + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 6 ≠ 4 := (hP m).mp hif
        omega
      · have hmbad : m % 6 = 4 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hm_good_mod : (n + (n + 1) / 5) % 6 ≠ 4 := by omega
  have hm_notdvd : ¬ 6 ∣ (n + (n + 1) / 5) + 2 := by
    intro hd
    have hm : ((n + (n + 1) / 5) + 2) % 6 = 0 := by omega
    omega
  have hcount_n : Nat.count (fun j => ∀ l < j, P10775991961304957851.f1 l < P10775991961304957851.f1 j) (n + (n + 1) / 5) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => ∀ l < j, P10775991961304957851.f1 l < P10775991961304957851.f1 j) n = n + (n + 1) / 5 := by
    have hnth_count : Nat.nth (fun j => ∀ l < j, P10775991961304957851.f1 l < P10775991961304957851.f1 j) (Nat.count (fun j => ∀ l < j, P10775991961304957851.f1 l < P10775991961304957851.f1 j) (n + (n + 1) / 5)) = n + (n + 1) / 5 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hf_m : P10775991961304957851.f1 (n + (n + 1) / 5) = n + (n + 1) / 5 := hf1_eq _ hm_notdvd
  have hfloor : ⌊((n : ℚ) + 1) / 5⌋ = (((n + 1) / 5 : ℕ) : ℤ) := by
    have hN1 : ((n + 1) / 5) * 5 ≤ n + 1 := by omega
    have hN2 : n + 1 < (((n + 1) / 5) + 1) * 5 := by omega
    have h1Q : ((((n + 1) / 5 : ℕ) : ℤ) : ℚ) * 5 ≤ (n : ℚ) + 1 := by
      exact_mod_cast hN1
    have h2Q : (n : ℚ) + 1 < (((((n + 1) / 5 : ℕ) : ℤ) : ℚ) + 1) * 5 := by
      exact_mod_cast hN2
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
      exact h1Q
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 5)]
      exact h2Q
  simp only [P10775991961304957851.a, A047256, A047256.P10615447941484584023.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hf_m, hfloor]
  push_cast
  ring
