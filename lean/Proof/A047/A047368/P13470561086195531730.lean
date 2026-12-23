import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[1, n^val(n+1, 7)]` -/
theorem A047368.P13470561086195531730.correct : A047368.P13470561086195531730.Spec := by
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
  have hP : ∀ j : ℕ, (P13470561086195531730.f1 j = P13470561086195531730.f2 j) ↔ j % 7 ≠ 6 := by
    intro j
    have hf1 : P13470561086195531730.f1 j = 1 := by
      simp [P13470561086195531730.f1]
    have hf2 : P13470561086195531730.f2 j = j ^ SequenceMachineLib.valuation (j + 1) 7 := by
      simp [P13470561086195531730.f2]
    rw [hf1, hf2]
    constructor
    · intro h hbad
      have hdvd : 7 ∣ j + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hvpos : 0 < SequenceMachineLib.valuation (j + 1) 7 := hv_pos (j + 1) (by omega) hdvd
      have hj1 : 1 < j := by omega
      have hgt : 1 < j ^ SequenceMachineLib.valuation (j + 1) 7 := by
        obtain ⟨w, hw⟩ : ∃ w, SequenceMachineLib.valuation (j + 1) 7 = w + 1 :=
          ⟨SequenceMachineLib.valuation (j + 1) 7 - 1, by omega⟩
        rw [hw, pow_succ]
        have hpos : 0 < j ^ w := pow_pos (by omega) w
        have hge : (1 : ℕ) * j ≤ j ^ w * j := mul_le_mul_of_nonneg_right hpos (Nat.zero_le j)
        rw [one_mul] at hge
        exact lt_of_lt_of_le hj1 hge
      omega
    · intro hgood
      have hnotdvd : ¬ 7 ∣ j + 1 := by
        intro hd
        have hm : (j + 1) % 7 = 0 := by omega
        omega
      have hv : SequenceMachineLib.valuation (j + 1) 7 = 0 := hv0 (j + 1) hnotdvd
      rw [hv, pow_zero]
  have hcountP : ∀ m : ℕ, Nat.count (fun j => P13470561086195531730.f1 j = P13470561086195531730.f2 j) m = m - m / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 7 ≠ 6 := (hP m).mp hif
        omega
      · have hmbad : m % 7 = 6 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hm_good_mod : (n + n / 6) % 7 ≠ 6 := by omega
  have hcount_n : Nat.count (fun j => P13470561086195531730.f1 j = P13470561086195531730.f2 j) (n + n / 6) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => P13470561086195531730.f1 j = P13470561086195531730.f2 j) n = n + n / 6 := by
    have hnth_count : Nat.nth (fun j => P13470561086195531730.f1 j = P13470561086195531730.f2 j) (Nat.count (fun j => P13470561086195531730.f1 j = P13470561086195531730.f2 j) (n + n / 6)) = n + n / 6 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hfloor : ⌊(7 * (n : ℚ)) / 6⌋ = ((n + n / 6 : ℕ) : ℤ) := by
    have hN1 : (n + n / 6) * 6 ≤ 7 * n := by omega
    have hN2 : 7 * n < (n + n / 6 + 1) * 6 := by omega
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 6)]
      exact_mod_cast hN1
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 6)]
      exact_mod_cast hN2
  simp only [P13470561086195531730.a, A047368, A047368.P644137771034393929.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hfloor]
