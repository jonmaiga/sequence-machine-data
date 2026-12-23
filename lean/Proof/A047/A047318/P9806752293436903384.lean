import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-val(2*n+1, 7)]` -/
theorem A047318.P9806752293436903384.correct : A047318.P9806752293436903384.Spec := by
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
  have hf1_le : ∀ j : ℕ, P9806752293436903384.f1 j ≤ (j : ℤ) := by
    intro j
    simp only [P9806752293436903384.f1, SequenceMachineLib.memo_apply]
    omega
  have hf1_eq : ∀ j : ℕ, ¬ 7 ∣ 2 * j + 1 → P9806752293436903384.f1 j = (j : ℤ) := by
    intro j hj
    have hv : SequenceMachineLib.valuation (2 * j + 1) 7 = 0 := hv0 (2 * j + 1) hj
    simp [P9806752293436903384.f1, hv]
  have hP : ∀ j : ℕ, (∀ l < j, P9806752293436903384.f1 l < P9806752293436903384.f1 j) ↔ j % 7 ≠ 3 := by
    intro j
    constructor
    · intro hrec hbad
      have hdvd : 7 ∣ 2 * j + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hjge : 3 ≤ j := by omega
      have hnot : ¬ 7 ∣ 2 * (j - 1) + 1 := by
        intro hd
        have hm1 : (2 * (j - 1) + 1) % 7 = 0 := by omega
        omega
      have hpre : P9806752293436903384.f1 (j - 1) = ((j - 1 : ℕ) : ℤ) := hf1_eq (j - 1) hnot
      have hvpos : 0 < SequenceMachineLib.valuation (2 * j + 1) 7 := hv_pos (2 * j + 1) (by omega) hdvd
      have hfj : P9806752293436903384.f1 j = (j : ℤ) - (SequenceMachineLib.valuation (2 * j + 1) 7 : ℤ) := by
        simp [P9806752293436903384.f1]
      have hlt := hrec (j - 1) (by omega)
      rw [hpre, hfj] at hlt
      omega
    · intro hgood l hl
      have hnotdvd : ¬ 7 ∣ 2 * j + 1 := by
        intro hd
        have hm : (2 * j + 1) % 7 = 0 := by omega
        omega
      have hfj : P9806752293436903384.f1 j = (j : ℤ) := hf1_eq j hnotdvd
      rw [hfj]
      have hle := hf1_le l
      omega
  have hcountP : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P9806752293436903384.f1 l < P9806752293436903384.f1 j) m = m - (m + 3) / 7 := by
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
  have hcount_n : Nat.count (fun j => ∀ l < j, P9806752293436903384.f1 l < P9806752293436903384.f1 j) (n + (n + 3) / 6) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => ∀ l < j, P9806752293436903384.f1 l < P9806752293436903384.f1 j) n = n + (n + 3) / 6 := by
    have hnth_count : Nat.nth (fun j => ∀ l < j, P9806752293436903384.f1 l < P9806752293436903384.f1 j) (Nat.count (fun j => ∀ l < j, P9806752293436903384.f1 l < P9806752293436903384.f1 j) (n + (n + 3) / 6)) = n + (n + 3) / 6 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hf_m : P9806752293436903384.f1 (n + (n + 3) / 6) = ((n + (n + 3) / 6 : ℕ) : ℤ) := hf1_eq _ hm_notdvd
  have hfloor : ⌊((n : ℤ) - 3 : ℚ) / 6⌋ = (((n + (n + 3) / 6 : ℕ) : ℤ) - ((n : ℤ) + 1)) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 6)]
      have hN1 : ((((n + (n + 3) / 6 : ℕ) : ℤ) - ((n : ℤ) + 1)) * 6 ≤ (n : ℤ) - 3) := by omega
      exact_mod_cast hN1
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 6)]
      have hN2 : ((n : ℤ) - 3) < (((((n + (n + 3) / 6 : ℕ) : ℤ) - ((n : ℤ) + 1)) + 1) * 6) := by omega
      exact_mod_cast hN2
  simp only [P9806752293436903384.a, A047318, A047318.P2905461629642307148.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hf_m, hfloor]
  omega
