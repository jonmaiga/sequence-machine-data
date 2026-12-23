import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[val(n+1, 6), 1]` -/
theorem A047226.P13553670649071622720.correct : A047226.P13553670649071622720.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 6 ∣ l → SequenceMachineLib.valuation l 6 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    rw [dif_neg (fun h => hl h.2.2)]
  have hv_step : ∀ l : ℕ, 0 < l → 6 ∣ l →
      SequenceMachineLib.valuation l 6 = SequenceMachineLib.valuation (l / 6) 6 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hval : ∀ j : ℕ, SequenceMachineLib.valuation (j + 1) 6 < 1 ↔ ¬ 6 ∣ (j + 1) := by
    intro j
    constructor
    · intro hlt hdvd
      have hpos : 0 < j + 1 := by omega
      rw [hv_step _ hpos hdvd] at hlt
      omega
    · intro hnd
      rw [hv0 _ hnd]
      omega
  have hP : ∀ j : ℕ, (P13553670649071622720.f1 j < P13553670649071622720.f2 j) ↔ j % 6 ≠ 5 := by
    intro j
    have hf1 : P13553670649071622720.f1 j = SequenceMachineLib.valuation (j + 1) 6 := by
      simp [P13553670649071622720.f1]
    have hf2 : P13553670649071622720.f2 j = 1 := by
      simp [P13553670649071622720.f2]
    rw [hf1, hf2, hval j]
    omega
  have hcountP : ∀ m : ℕ,
      Nat.count (fun j => P13553670649071622720.f1 j < P13553670649071622720.f2 j) m =
        m - m / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hm : m % 6 ≠ 5 := (hP m).mp hif
        omega
      · have hm : m % 6 = 5 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hc_mod : (6 * n / 5) % 6 ≠ 5 := by omega
  have hcount_cand : Nat.count (fun j => P13553670649071622720.f1 j < P13553670649071622720.f2 j)
      (6 * n / 5) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => P13553670649071622720.f1 j < P13553670649071622720.f2 j) n =
      6 * n / 5 := by
    have hnth_count : Nat.nth (fun j => P13553670649071622720.f1 j < P13553670649071622720.f2 j)
        (Nat.count (fun j => P13553670649071622720.f1 j < P13553670649071622720.f2 j)
          (6 * n / 5)) = 6 * n / 5 := by
      apply Nat.nth_count
      exact (hP _).mpr hc_mod
    rw [hcount_cand] at hnth_count
    exact hnth_count
  have hfloor : ⌊(6 * n : ℚ) / 5⌋ = (((6 * n / 5 : ℕ)) : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
      have hm : (6 * n / 5) * 5 ≤ 6 * n := by omega
      exact_mod_cast hm
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 5)]
      have hm : 6 * n < (6 * n / 5 + 1) * 5 := by omega
      exact_mod_cast hm
  have ha_eq : P13553670649071622720.a n =
      Nat.nth (fun j => P13553670649071622720.f1 j < P13553670649071622720.f2 j) n := by
    simp only [P13553670649071622720.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hA_eq : A047226 (n + 1) = ⌊(6 * n : ℚ) / 5⌋ := rfl
  rw [ha_eq, hA_eq, hnthP, hfloor]
