import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3-floor(cot(2)^n)]` -/
theorem A047276.P14963819306686942408.correct : A047276.P14963819306686942408.Spec := by
  intro n
  have hs_half_abs : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hs1 := Real.sin_bound (x := (1 / 2 : ℝ)) hs_half_abs
  have hc1 := Real.cos_bound (x := (1 / 2 : ℝ)) hs_half_abs
  rw [abs_le] at hs1 hc1
  have hs_low : (47 / 100 : ℝ) ≤ Real.sin (1 / 2) := by linarith [hs1.1]
  have hs_high : Real.sin (1 / 2) ≤ (49 / 100 : ℝ) := by linarith [hs1.2]
  have hc_low : (87 / 100 : ℝ) ≤ Real.cos (1 / 2) := by linarith [hc1.1]
  have hc_high : Real.cos (1 / 2) ≤ (88 / 100 : ℝ) := by linarith [hc1.2]
  have hsin1_eq : Real.sin 1 = 2 * Real.sin (1 / 2) * Real.cos (1 / 2) := by
    simpa using Real.sin_two_mul (1 / 2 : ℝ)
  have hcos1_eq : Real.cos 1 = 2 * Real.cos (1 / 2) ^ 2 - 1 := by
    simpa using Real.cos_two_mul (1 / 2 : ℝ)
  have hsin1_low : (81 / 100 : ℝ) ≤ Real.sin 1 := by
    rw [hsin1_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs_low) (sub_nonneg.mpr hc_low), hs_low, hc_low]
  have hsin1_high : Real.sin 1 ≤ (87 / 100 : ℝ) := by
    rw [hsin1_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs_high) (sub_nonneg.mpr hc_high), hs_high, hc_high]
  have hcos1_low : (51 / 100 : ℝ) ≤ Real.cos 1 := by
    rw [hcos1_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc_low) (show (0 : ℝ) ≤ Real.cos (1 / 2) + 87 / 100 by linarith), hc_low]
  have hcos1_high : Real.cos 1 ≤ (55 / 100 : ℝ) := by
    rw [hcos1_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc_high) (show (0 : ℝ) ≤ 88 / 100 + Real.cos (1 / 2) by linarith), hc_high]
  have hsin2_eq : Real.sin 2 = 2 * Real.sin 1 * Real.cos 1 := by
    simpa using Real.sin_two_mul (1 : ℝ)
  have hcos2_eq : Real.cos 2 = 2 * Real.cos 1 ^ 2 - 1 := by
    simpa using Real.cos_two_mul (1 : ℝ)
  have hsin2_low : (82 / 100 : ℝ) ≤ Real.sin 2 := by
    rw [hsin2_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsin1_low) (sub_nonneg.mpr hcos1_low), hsin1_low, hcos1_low]
  have hsin2_high : Real.sin 2 ≤ (96 / 100 : ℝ) := by
    rw [hsin2_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsin1_high) (sub_nonneg.mpr hcos1_high), hsin1_high, hcos1_high]
  have hcos2_low : (-49 / 100 : ℝ) ≤ Real.cos 2 := by
    rw [hcos2_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcos1_low) (show (0 : ℝ) ≤ Real.cos 1 + 51 / 100 by linarith), hcos1_low]
  have hcos2_high : Real.cos 2 ≤ (-39 / 100 : ℝ) := by
    rw [hcos2_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcos1_high) (show (0 : ℝ) ≤ 55 / 100 + Real.cos 1 by linarith), hcos1_high]
  have hsin2_pos : (0 : ℝ) < Real.sin 2 := by linarith
  have hcot_low : -(2 / 3 : ℝ) < Real.cot 2 := by
    rw [Real.cot_eq_cos_div_sin, lt_div_iff₀ hsin2_pos]
    linarith [hsin2_low, hcos2_low]
  have hcot_high : Real.cot 2 < -(1 / 3 : ℝ) := by
    rw [Real.cot_eq_cos_div_sin, div_lt_iff₀ hsin2_pos]
    linarith [hsin2_high, hcos2_high]
  have hc_neg : Real.cot 2 < 0 := by linarith [hcot_high]
  have hc_gt : (-1 : ℝ) < Real.cot 2 := by linarith [hcot_low]
  have hc_ne : Real.cot 2 ≠ 0 := ne_of_lt hc_neg
  have hc_abs : |Real.cot 2| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hc_gt, hc_neg]
  have hpow_abs : ∀ n, n ≠ 0 → |Real.cot 2 ^ n| < 1 := by
    intro n hn
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hc_abs hn
  have hsqpos : ∀ x : ℝ, x ≠ 0 → 0 < x * x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hxlt | hxgt
    · have hpos : (0 : ℝ) < (-x) * (-x) := mul_pos (by linarith) (by linarith)
      nlinarith [hpos]
    · exact mul_pos hxgt hxgt
  have hf_odd : ∀ n, Odd n → P14963819306686942408.f1 n = 4 := by
    intro n hn
    obtain ⟨k, hk⟩ := hn
    have hpos_factor : (0 : ℝ) < Real.cot 2 ^ k * Real.cot 2 ^ k :=
      hsqpos _ (pow_ne_zero k hc_ne)
    have heq : Real.cot 2 ^ n = (Real.cot 2 ^ k * Real.cot 2 ^ k) * Real.cot 2 := by
      rw [hk, pow_succ, show 2 * k = k + k by ring, pow_add]
    have hneg : Real.cot 2 ^ n < 0 := by
      rw [heq]
      exact mul_neg_of_pos_of_neg hpos_factor hc_neg
    have habs := hpow_abs n (by omega)
    rw [abs_lt] at habs
    have hfloor : ⌊Real.cot 2 ^ n⌋ = -1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith [habs.1, habs.2, hneg]
    simp [P14963819306686942408.f1, hfloor]
  have hf_even : ∀ n, Even n → n ≠ 0 → P14963819306686942408.f1 n = 3 := by
    intro n hn hn0
    obtain ⟨k, hk⟩ := hn
    have hpos : (0 : ℝ) < Real.cot 2 ^ n := by
      rw [hk, pow_add]
      exact hsqpos _ (pow_ne_zero k hc_ne)
    have habs := hpow_abs n hn0
    rw [abs_lt] at habs
    have hfloor : ⌊Real.cot 2 ^ n⌋ = 0 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith [habs.1, habs.2, hpos]
    simp [P14963819306686942408.f1, hfloor]
  have hf0 : P14963819306686942408.f1 0 = 2 := by
    simp [P14963819306686942408.f1]
  have ha0 : P14963819306686942408.a 0 = 2 := by
    simp [P14963819306686942408.a, hf0]
  have ha_succ : ∀ k, P14963819306686942408.a (k + 1) =
      P14963819306686942408.a k + P14963819306686942408.f1 (k + 1) := by
    intro k
    simp only [P14963819306686942408.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
  have hb0 : A047276.P16660168488954150378.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := 0) (by simp)
    simpa [A047276.P16660168488954150378.a] using h
  have hb_succ : ∀ k, A047276.P16660168488954150378.a (k + 1) =
      7 * ((k : ℤ) + 2) - A047276.P16660168488954150378.a k - 6 := by
    intro k
    have h := SequenceMachineLib.rec_of_le [2]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := k + 1) (by simp)
    have hk : A047276.P16660168488954150378.a (k + 1) =
        7 * (((k : ℤ) + 1) + 1) - A047276.P16660168488954150378.a k - 6 := by
      simpa [A047276.P16660168488954150378.a] using h
    rw [hk]
    ring
  have hBpair : ∀ m, A047276.P16660168488954150378.a (2 * m) = 7 * (m : ℤ) + 2 ∧
      A047276.P16660168488954150378.a (2 * m + 1) = 7 * (m : ℤ) + 6 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simpa using hb0
      · simpa [hb0] using hb_succ 0
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hmid : A047276.P16660168488954150378.a ((2 * m + 1) + 1) =
          7 * (m : ℤ) + 9 := by
        rw [hb_succ, ih1]
        push_cast
        ring
      constructor
      · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, hmid]
        push_cast
        ring
      · rw [show 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 by ring, hb_succ, hmid]
        push_cast
        ring
  have hApair : ∀ m, P14963819306686942408.a (2 * m) = 7 * (m : ℤ) + 2 ∧
      P14963819306686942408.a (2 * m + 1) = 7 * (m : ℤ) + 6 := by
    intro m
    induction m with
    | zero =>
      have hf1val : P14963819306686942408.f1 1 = 4 := hf_odd 1 ⟨0, rfl⟩
      constructor
      · simpa using ha0
      · simpa [ha0, hf1val] using ha_succ 0
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hf_even_val : P14963819306686942408.f1 ((2 * m + 1) + 1) = 3 :=
        hf_even _ ⟨m + 1, by ring⟩ (by omega)
      have hf_odd_val : P14963819306686942408.f1 (((2 * m + 1) + 1) + 1) = 4 :=
        hf_odd _ ⟨m + 1, by ring⟩
      have hmid : P14963819306686942408.a ((2 * m + 1) + 1) = 7 * (m : ℤ) + 9 := by
        rw [ha_succ, ih1, hf_even_val]
        push_cast
        ring
      constructor
      · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, hmid]
        push_cast
        ring
      · rw [show 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 by ring, ha_succ, hmid, hf_odd_val]
        push_cast
        ring
  have hAB : P14963819306686942408.a n = A047276.P16660168488954150378.a n := by
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨m, hm⟩ := hn
      have hn2 : n = 2 * m := by omega
      rw [hn2, (hApair m).1, (hBpair m).1]
    · obtain ⟨m, hm⟩ := hn
      rw [hm, (hApair m).2, (hBpair m).2]
  simp only [A047276, Nat.add_sub_cancel]
  exact hAB
