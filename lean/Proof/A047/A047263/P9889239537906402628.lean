import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-val(n+3, 6)]` -/
theorem A047263.P9889239537906402628.correct : A047263.P9889239537906402628.Spec := by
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
  have hf1_le : ∀ j : ℕ, P9889239537906402628.f1 j ≤ (j : ℤ) := by
    intro j
    simp only [P9889239537906402628.f1, SequenceMachineLib.memo_apply]
    omega
  have hf1_eq : ∀ j : ℕ, ¬ 6 ∣ j + 3 → P9889239537906402628.f1 j = (j : ℤ) := by
    intro j hj
    have hv : SequenceMachineLib.valuation (j + 3) 6 = 0 := hv0 (j + 3) hj
    simp [P9889239537906402628.f1, hv]
  have hP : ∀ j : ℕ, (∀ l < j, P9889239537906402628.f1 l < P9889239537906402628.f1 j) ↔ j % 6 ≠ 3 := by
    intro j
    constructor
    · intro hrec hbad
      have hdvd : 6 ∣ j + 3 := Nat.dvd_of_mod_eq_zero (by omega)
      have hjge : 3 ≤ j := by omega
      have hnot : ¬ 6 ∣ (j - 1) + 3 := by
        intro hd
        omega
      have hpre : P9889239537906402628.f1 (j - 1) = ((j - 1 : ℕ) : ℤ) := hf1_eq (j - 1) hnot
      have hvpos : 0 < SequenceMachineLib.valuation (j + 3) 6 := hv_pos (j + 3) (by omega) hdvd
      have hfj : P9889239537906402628.f1 j = (j : ℤ) - (SequenceMachineLib.valuation (j + 3) 6 : ℤ) := by
        simp [P9889239537906402628.f1]
      have hlt := hrec (j - 1) (by omega)
      rw [hpre, hfj] at hlt
      omega
    · intro hgood l hl
      have hnotdvd : ¬ 6 ∣ j + 3 := by
        intro hd
        have hm : (j + 3) % 6 = 0 := by omega
        omega
      have hfj : P9889239537906402628.f1 j = (j : ℤ) := hf1_eq j hnotdvd
      rw [hfj]
      have hle := hf1_le l
      omega
  have hcountP : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P9889239537906402628.f1 l < P9889239537906402628.f1 j) m = m - (m + 2) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 6 ≠ 3 := (hP m).mp hif
        omega
      · have hmbad : m % 6 = 3 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hm_good_mod : (n + (n + 2) / 5) % 6 ≠ 3 := by omega
  have hm_notdvd : ¬ 6 ∣ (n + (n + 2) / 5) + 3 := by
    intro hd
    have hm : ((n + (n + 2) / 5) + 3) % 6 = 0 := by omega
    omega
  have hcount_n : Nat.count (fun j => ∀ l < j, P9889239537906402628.f1 l < P9889239537906402628.f1 j) (n + (n + 2) / 5) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => ∀ l < j, P9889239537906402628.f1 l < P9889239537906402628.f1 j) n = n + (n + 2) / 5 := by
    have hnth_count : Nat.nth (fun j => ∀ l < j, P9889239537906402628.f1 l < P9889239537906402628.f1 j) (Nat.count (fun j => ∀ l < j, P9889239537906402628.f1 l < P9889239537906402628.f1 j) (n + (n + 2) / 5)) = n + (n + 2) / 5 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hf_m : P9889239537906402628.f1 (n + (n + 2) / 5) = ((n + (n + 2) / 5 : ℕ) : ℤ) := hf1_eq _ hm_notdvd
  have hint1 : ((((n + 2) / 5 : ℕ) : ℤ) - 1) * 5 ≤ (n : ℤ) - 3 := by omega
  have hint2 : (n : ℤ) - 3 < (((((n + 2) / 5 : ℕ) : ℤ) - 1) + 1) * 5 := by omega
  have hfloor : ⌊((n : ℤ) - 3 : ℚ) / 5⌋ = (((n + 2) / 5 : ℕ) : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
      exact_mod_cast hint1
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 5)]
      exact_mod_cast hint2
  simp only [P9889239537906402628.a, A047263, A047263.P10177617567604490545.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hf_m, hfloor]
  push_cast
  ring
