import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[gcd(n, val(2*n+1, 7))]` -/
theorem A047318.P9720793014481195082.correct : A047318.P9720793014481195082.Spec := by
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
  have hf1_le : ∀ j : ℕ, P9720793014481195082.f1 j ≤ j := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj0
    · have hv : SequenceMachineLib.valuation (2 * 0 + 1) 7 = 0 := hv0 _ (by norm_num)
      simp [P9720793014481195082.f1, hv]
    · have hle : Nat.gcd j (SequenceMachineLib.valuation (2 * j + 1) 7) ≤ j :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) (Nat.gcd_dvd_left _ _)
      simpa [P9720793014481195082.f1] using hle
  have hf1_eq : ∀ j : ℕ, ¬ 7 ∣ 2 * j + 1 → P9720793014481195082.f1 j = j := by
    intro j hj
    have hv : SequenceMachineLib.valuation (2 * j + 1) 7 = 0 := hv0 (2 * j + 1) hj
    simp [P9720793014481195082.f1, hv]
  have hP : ∀ j : ℕ, (∀ l < j, P9720793014481195082.f1 l < P9720793014481195082.f1 j) ↔ j % 7 ≠ 3 := by
    intro j
    constructor
    · intro hrec hbad
      have hdvd : 7 ∣ 2 * j + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hjge : 3 ≤ j := by omega
      have hnot : ¬ 7 ∣ 2 * (j - 1) + 1 := by
        intro hd
        have hm : (2 * (j - 1) + 1) % 7 = 0 := by omega
        omega
      have hpre : P9720793014481195082.f1 (j - 1) = j - 1 := hf1_eq (j - 1) hnot
      have hvpos : 0 < SequenceMachineLib.valuation (2 * j + 1) 7 := hv_pos (2 * j + 1) (by omega) hdvd
      have hf_le_v : P9720793014481195082.f1 j ≤ SequenceMachineLib.valuation (2 * j + 1) 7 := by
        simp only [P9720793014481195082.f1, SequenceMachineLib.memo_apply]
        exact Nat.le_of_dvd hvpos (Nat.gcd_dvd_right _ _)
      have hle := hv_le (2 * j + 1)
      have hfbound : P9720793014481195082.f1 j ≤ j - 1 := by omega
      have hlt := hrec (j - 1) (by omega)
      omega
    · intro hgood l hl
      have hnotdvd : ¬ 7 ∣ 2 * j + 1 := by
        intro hd
        have hm : (2 * j + 1) % 7 = 0 := by omega
        omega
      have hfj : P9720793014481195082.f1 j = j := hf1_eq j hnotdvd
      rw [hfj]
      have hle := hf1_le l
      omega
  have hcountP : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P9720793014481195082.f1 l < P9720793014481195082.f1 j) m = m - (m + 3) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 7 ≠ 3 := (hP m).mp hif
        omega
      · have hmbad : m % 7 = 3 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hm_good_mod : (n + (n + 3) / 6) % 7 ≠ 3 := by omega
  have hm_notdvd : ¬ 7 ∣ 2 * (n + (n + 3) / 6) + 1 := by
    intro hd
    have hm : (2 * (n + (n + 3) / 6) + 1) % 7 = 0 := by omega
    omega
  have hcount_n : Nat.count (fun j => ∀ l < j, P9720793014481195082.f1 l < P9720793014481195082.f1 j) (n + (n + 3) / 6) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => ∀ l < j, P9720793014481195082.f1 l < P9720793014481195082.f1 j) n = n + (n + 3) / 6 := by
    have hnth_count : Nat.nth (fun j => ∀ l < j, P9720793014481195082.f1 l < P9720793014481195082.f1 j) (Nat.count (fun j => ∀ l < j, P9720793014481195082.f1 l < P9720793014481195082.f1 j) (n + (n + 3) / 6)) = n + (n + 3) / 6 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hf_m : P9720793014481195082.f1 (n + (n + 3) / 6) = n + (n + 3) / 6 := hf1_eq _ hm_notdvd
  have hfloor : ⌊((n : ℤ) - 3 : ℚ) / 6⌋ = (((n + 3) / 6 : ℕ) : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 6)]
      have hint : ((((n + 3) / 6 : ℕ) : ℤ) - 1) * 6 ≤ (n : ℤ) - 3 := by omega
      exact_mod_cast hint
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 6)]
      have hint : (n : ℤ) - 3 < (((((n + 3) / 6 : ℕ) : ℤ) - 1) + 1) * 6 := by omega
      exact_mod_cast hint
  simp only [P9720793014481195082.a, A047318, A047318.P2905461629642307148.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hf_m, hfloor]
  push_cast
  ring
