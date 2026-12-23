import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[val(n+3, 6), 1]` -/
theorem A047263.P5033922501091718525.correct : A047263.P5033922501091718525.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 6 ∣ l → SequenceMachineLib.valuation l 6 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_step : ∀ l : ℕ, 0 < l → 6 ∣ l →
      SequenceMachineLib.valuation l 6 = SequenceMachineLib.valuation (l / 6) 6 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hP : ∀ j : ℕ, (P5033922501091718525.f1 j < P5033922501091718525.f2 j) ↔ j % 6 ≠ 3 := by
    intro j
    have hf1 : P5033922501091718525.f1 j = SequenceMachineLib.valuation (j + 3) 6 := by
      simp [P5033922501091718525.f1]
    have hf2 : P5033922501091718525.f2 j = 1 := by
      simp [P5033922501091718525.f2]
    rw [hf1, hf2]
    constructor
    · intro hlt hbad
      have h6 : 6 ∣ j + 3 := by omega
      have hge : 1 ≤ SequenceMachineLib.valuation (j + 3) 6 := by
        rw [hv_step _ (by omega) h6]
        omega
      omega
    · intro hgood
      have hnot : ¬ 6 ∣ j + 3 := by omega
      rw [hv0 _ hnot]
      omega
  have hcountP : ∀ m : ℕ,
      Nat.count (fun j => P5033922501091718525.f1 j < P5033922501091718525.f2 j) m =
        m - (m + 2) / 6 := by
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
  have hcount_n : Nat.count (fun j => P5033922501091718525.f1 j < P5033922501091718525.f2 j)
      (n + (n + 2) / 5) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => P5033922501091718525.f1 j < P5033922501091718525.f2 j) n =
      n + (n + 2) / 5 := by
    have hnth_count : Nat.nth (fun j => P5033922501091718525.f1 j < P5033922501091718525.f2 j)
        (Nat.count (fun j => P5033922501091718525.f1 j < P5033922501091718525.f2 j)
          (n + (n + 2) / 5)) = n + (n + 2) / 5 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hfloor : ⌊((n : ℤ) - 3 : ℚ) / 5⌋ = (((n + 2) / 5 : ℕ) : ℤ) - 1 := by
    have hnat : 5 * ((n + 2) / 5) + (n + 2) % 5 = n + 2 := Nat.div_add_mod (n + 2) 5
    have hr : (n + 2) % 5 < 5 := by omega
    have hQ : (n : ℚ) + 2 =
        5 * (((n + 2) / 5 : ℕ) : ℚ) + (((n + 2) % 5 : ℕ) : ℚ) := by
      have hc : (((5 * ((n + 2) / 5) + (n + 2) % 5 : ℕ)) : ℚ) = (((n + 2 : ℕ)) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hc
      linarith
    have hr0Q : (0 : ℚ) ≤ (((n + 2) % 5 : ℕ) : ℚ) := by
      exact_mod_cast Nat.zero_le ((n + 2) % 5)
    have hr5Q : (((n + 2) % 5 : ℕ) : ℚ) < 5 := by
      exact_mod_cast hr
    have h1 : (((n + 2) / 5 : ℕ) : ℚ) - 1 ≤ ((n : ℚ) - 3) / 5 := by
      linarith [hQ, hr0Q]
    have h2 : ((n : ℚ) - 3) / 5 < (((n + 2) / 5 : ℕ) : ℚ) - 1 + 1 := by
      linarith [hQ, hr5Q]
    rw [Int.floor_eq_iff]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    exact ⟨h1, h2⟩
  simp only [P5033922501091718525.a, A047263,
    A047263.P10177617567604490545.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hfloor]
  push_cast
  ring
