import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[char[lcm(2, n+1)]+2]` -/
theorem A047211.P12210019316031516288.correct : A047211.P12210019316031516288.Spec := by
  intro n
  have hf2 : ∀ j, P12210019316031516288.f2 j = Nat.lcm 2 (j + 1) := by
    intro j
    simp only [P12210019316031516288.f2, SequenceMachineLib.memo_apply]
  have hdvd_lcm : ∀ k, 2 ∣ Nat.lcm 2 k := by
    intro k
    have hmul := Nat.gcd_mul_lcm 2 k
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right 2 k
    have hg_ne : Nat.gcd 2 k ≠ 0 := by
      rintro hz
      have hgl := Nat.gcd_dvd_left 2 k
      rw [hz] at hgl
      simp at hgl
    have hl2 : Nat.gcd 2 k * Nat.lcm 2 k = Nat.gcd 2 k * (2 * t) := by
      rw [hmul]
      linear_combination 2 * ht
    have hl : Nat.lcm 2 k = 2 * t := mul_left_cancel₀ hg_ne hl2
    exact ⟨t, hl⟩
  have hex_iff : ∀ m, (∃ j, P12210019316031516288.f2 j = m) ↔ (2 ∣ m ∧ m ≠ 0) := by
    intro m
    constructor
    · rintro ⟨j, hj⟩
      rw [hf2 j] at hj
      constructor
      · rw [← hj]
        exact hdvd_lcm (j + 1)
      · rw [← hj]
        intro hz
        have hmul := Nat.gcd_mul_lcm 2 (j + 1)
        rw [hz, mul_zero] at hmul
        omega
    · intro h
      obtain ⟨hdvd, hmne⟩ := h
      refine ⟨m - 1, ?_⟩
      rw [hf2]
      have hj1 : m - 1 + 1 = m := by omega
      rw [hj1]
      have hgcd : Nat.gcd 2 m = 2 :=
        Nat.dvd_antisymm (Nat.gcd_dvd_left 2 m) (Nat.dvd_gcd (dvd_refl 2) hdvd)
      have hmul := Nat.gcd_mul_lcm 2 m
      rw [hgcd] at hmul
      exact mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ 0) hmul
  have hf1 : ∀ m, P12210019316031516288.f1 m = (if 2 ∣ m ∧ m ≠ 0 then 1 else 0) + 2 := by
    intro m
    simp only [P12210019316031516288.f1, SequenceMachineLib.memo_apply]
    by_cases h : 2 ∣ m ∧ m ≠ 0
    · rw [if_pos ((hex_iff m).mpr h), if_pos h]
    · rw [if_neg (fun hex => h ((hex_iff m).mp hex)), if_neg h]
  have hsum : ∀ m, ∑ j ∈ Finset.range (m + 1), P12210019316031516288.f1 j = 2 * (m + 1) + m / 2 := by
    intro m
    induction m with
    | zero => simp [hf1 0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hf1 (m + 1)]
      by_cases h : 2 ∣ (m + 1)
      · have hc : 2 ∣ (m + 1) ∧ m + 1 ≠ 0 := ⟨h, by omega⟩
        rw [if_pos hc]
        obtain ⟨t, ht⟩ := h
        omega
      · have hc : ¬ (2 ∣ (m + 1) ∧ m + 1 ≠ 0) := by
          intro hc
          exact h hc.1
        rw [if_neg hc]
        have hne : (m + 1) % 2 ≠ 0 := by
          intro hm
          apply h
          exact Nat.dvd_of_mod_eq_zero hm
        have hlt : (m + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
  have ha_eq_nat : ∀ m, P12210019316031516288.a m = 2 * (m + 1) + m / 2 := by
    intro m
    simp only [P12210019316031516288.a, SequenceMachineLib.memo_apply]
    rw [hsum m]
  have ha_left : (P12210019316031516288.a n : ℤ) = 2 * ((n : ℤ) + 1) + ((n / 2 : ℕ) : ℤ) := by
    rw [ha_eq_nat n]
    push_cast
    ring
  rw [ha_left]
  simp only [A047211, A047211.P10684365419196022645.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hdiv : n / 2 = k := by omega
    rw [hdiv, hk]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · have hdiv : n / 2 = k := by omega
    rw [hdiv, hk]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
