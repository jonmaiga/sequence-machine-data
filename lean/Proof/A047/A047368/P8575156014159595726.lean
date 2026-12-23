import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n^val(n+1, 7), 2]` -/
theorem A047368.P8575156014159595726.correct : A047368.P8575156014159595726.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 7 ∣ l → SequenceMachineLib.valuation l 7 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_step : ∀ l : ℕ, 0 < l → 7 ∣ l →
      SequenceMachineLib.valuation l 7 = SequenceMachineLib.valuation (l / 7) 7 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hP : ∀ j : ℕ, (P8575156014159595726.f1 j < P8575156014159595726.f2 j) ↔ j % 7 ≠ 6 := by
    intro j
    have hf1 : P8575156014159595726.f1 j = j ^ SequenceMachineLib.valuation (j + 1) 7 := by
      simp [P8575156014159595726.f1]
    have hf2 : P8575156014159595726.f2 j = 2 := by
      simp [P8575156014159595726.f2]
    rw [hf1, hf2]
    by_cases hdvd : 7 ∣ j + 1
    · have hv := hv_step (j + 1) (by omega) hdvd
      have hjge : 6 ≤ j := by omega
      have hpow : 1 ≤ j ^ SequenceMachineLib.valuation ((j + 1) / 7) 7 :=
        pow_pos (by omega : 0 < j) _
      have hle : j ≤ j ^ SequenceMachineLib.valuation ((j + 1) / 7) 7 * j := by
        calc j = 1 * j := by ring
          _ ≤ j ^ SequenceMachineLib.valuation ((j + 1) / 7) 7 * j :=
            mul_le_mul_of_nonneg_right hpow (Nat.zero_le j)
      have hnot : ¬ j ^ SequenceMachineLib.valuation (j + 1) 7 < 2 := by
        rw [hv, pow_succ]
        omega
      constructor
      · intro hlt
        exact absurd hlt hnot
      · intro hmod
        exfalso
        apply hmod
        omega
    · have hv := hv0 (j + 1) hdvd
      have hm : j % 7 ≠ 6 := by omega
      rw [hv, pow_zero]
      exact ⟨fun _ => hm, fun _ => by norm_num⟩
  have hcountP : ∀ m : ℕ,
      Nat.count (fun j => P8575156014159595726.f1 j < P8575156014159595726.f2 j) m =
        m - m / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hm : m % 7 ≠ 6 := (hP m).mp hif
        omega
      · have hm : m % 7 = 6 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hc_mod : (n + n / 6) % 7 ≠ 6 := by omega
  have hcount_cand : Nat.count (fun j => P8575156014159595726.f1 j < P8575156014159595726.f2 j)
      (n + n / 6) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => P8575156014159595726.f1 j < P8575156014159595726.f2 j) n =
      n + n / 6 := by
    have hnth_count : Nat.nth (fun j => P8575156014159595726.f1 j < P8575156014159595726.f2 j)
        (Nat.count (fun j => P8575156014159595726.f1 j < P8575156014159595726.f2 j)
          (n + n / 6)) = n + n / 6 := by
      apply Nat.nth_count
      exact (hP _).mpr hc_mod
    rw [hcount_cand] at hnth_count
    exact hnth_count
  have hfloor : ⌊(7 * (n : ℚ)) / 6⌋ = (((n + n / 6) : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 6)]
      have hm : (n + n / 6) * 6 ≤ 7 * n := by omega
      exact_mod_cast hm
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 6)]
      have hm : 7 * n < (n + n / 6 + 1) * 6 := by omega
      exact_mod_cast hm
  simp only [P8575156014159595726.a, A047368,
    A047368.P644137771034393929.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hfloor]
