import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((1+x+4x^2+x^3)/(1-x-x^3+x^4))` -/
theorem A047278.P16482355125566537786.correct : A047278.P16482355125566537786.Spec := by
  show ∀ n, P16482355125566537786.a n = A047278 (n + 1)
  have ha : ∀ k : ℕ, P16482355125566537786.a k = SequenceMachineLib.ogf [1, 1, 4, 1] [1, -1, 0, -1, 1] k := by
    intro k
    simp [P16482355125566537786.a]
  have hl0 : P16482355125566537786.a 0 = 1 := by
    simp [ha, SequenceMachineLib.ogf_zero]
  have hl1 : P16482355125566537786.a 1 = 2 := by
    rw [ha, SequenceMachineLib.ogf_apply]
    simp only [← ha]
    simp [Finset.sum_range_succ, List.getD, hl0]
  have hl2 : P16482355125566537786.a 2 = 6 := by
    rw [ha, SequenceMachineLib.ogf_apply]
    simp only [← ha]
    simp [Finset.sum_range_succ, List.getD, hl0, hl1]
  have hl3 : P16482355125566537786.a 3 = 8 := by
    rw [ha, SequenceMachineLib.ogf_apply]
    simp only [← ha]
    simp [Finset.sum_range_succ, List.getD, hl0, hl1, hl2]
  have hl4 : P16482355125566537786.a 4 = 9 := by
    rw [ha, SequenceMachineLib.ogf_apply]
    simp only [← ha]
    simp [Finset.sum_range_succ, List.getD, hl0, hl1, hl2, hl3]
  have hl5 : P16482355125566537786.a 5 = 13 := by
    rw [ha, SequenceMachineLib.ogf_apply]
    simp only [← ha]
    simp [Finset.sum_range_succ, List.getD, hl0, hl1, hl2, hl3, hl4]
  have hP0 : A047278.P9168122148482022948.a 0 = 1 := by
    show (((21 * ((0 : ℕ) + 1) : ℤ) - 15 : ℝ) + 6 * Real.cos ((2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3) + 4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3)) / 9 = 1
    have harg : (2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by
      push_cast
      ring
    rw [harg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsq : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 := Real.mul_self_sqrt (by norm_num)
    have ht : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
      rw [show (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) by ring, hsq]
      norm_num
    rw [ht]
    norm_num
  have hP1 : A047278.P9168122148482022948.a 1 = 2 := by
    show (((21 * ((1 : ℕ) + 1) : ℤ) - 15 : ℝ) + 6 * Real.cos ((2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3) + 4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3)) / 9 = 2
    have harg : (2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by
      push_cast
      ring
    rw [harg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsq : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 := Real.mul_self_sqrt (by norm_num)
    have ht : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
      rw [show (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ))) by ring, hsq]
      norm_num
    rw [ht]
    norm_num
  have hP2 : A047278.P9168122148482022948.a 2 = 6 := by
    show (((21 * ((2 : ℕ) + 1) : ℤ) - 15 : ℝ) + 6 * Real.cos ((2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3) + 4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3)) / 9 = 6
    have harg : (2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3 = 2 * Real.pi := by
      push_cast
      ring
    rw [harg, Real.cos_two_pi, Real.sin_two_pi]
    norm_num
  have hPshift : ∀ k : ℕ, A047278.P9168122148482022948.a (k + 3) = A047278.P9168122148482022948.a k + 7 := by
    intro k
    simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
    have e : (2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) = 2 * (((k : ℝ)) + 1) * Real.pi / 3 + 2 * Real.pi := by
      push_cast
      ring
    rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]
    push_cast
    ring
  have hPnn : ∀ k : ℕ, 0 ≤ A047278.P9168122148482022948.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> simp only [hP0, hP1, hP2] <;> norm_num
      · have hs := hPshift (k - 3)
        rw [show k - 3 + 3 = k by omega] at hs
        rw [hs]
        have hik := ih (k - 3) (by omega)
        linarith
  have hround7 : ∀ x : ℝ, 0 ≤ x → SequenceMachineLib.roundAway (x + 7) = SequenceMachineLib.roundAway x + 7 := by
    intro x hx
    simp only [SequenceMachineLib.roundAway]
    rw [if_pos (by linarith), if_pos hx]
    have e : x + 7 + 1 / 2 = (x + 1 / 2) + ((7 : ℤ) : ℝ) := by push_cast; ring
    rw [e, Int.floor_add_intCast]
  have hBshift : ∀ n : ℕ, 3 ≤ n → A047278 (n + 1) = A047278 (n - 3 + 1) + 7 := by
    intro n hn
    have e1 : A047278 (n + 1) = SequenceMachineLib.roundAway (A047278.P9168122148482022948.a n) := by simp [A047278]
    have e2 : A047278 (n - 3 + 1) = SequenceMachineLib.roundAway (A047278.P9168122148482022948.a (n - 3)) := by simp [A047278]
    rw [e1, e2]
    have hs := hPshift (n - 3)
    rw [show n - 3 + 3 = n by omega] at hs
    rw [hs, hround7 _ (hPnn _)]
  have ha_shift : ∀ n : ℕ, 3 ≤ n → P16482355125566537786.a n = P16482355125566537786.a (n - 3) + 7 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hn6 : 6 ≤ n
      · have hrec : P16482355125566537786.a n = P16482355125566537786.a (n - 1) + P16482355125566537786.a (n - 3) - P16482355125566537786.a (n - 4) := by
          simp only [P16482355125566537786.a, SequenceMachineLib.memo_apply]
          rw [SequenceMachineLib.ogf_eq_lags [1, 1, 4, 1] [1, -1, 0, -1, 1] n (by show 4 ≤ n; omega) (by show 5 ≤ n + 1; omega)]
          simp [Finset.sum_range_succ, List.getD] <;> ring
        have ih1 := ih (n - 1) (by omega) (by omega)
        rw [hrec, ih1, show n - 1 - 3 = n - 4 by omega]
        ring
      · interval_cases n <;> simp [hl0, hl1, hl2, hl3, hl4, hl5]
  have hB0 : A047278 (0 + 1) = 1 := by
    have e : A047278 (0 + 1) = SequenceMachineLib.roundAway (1 : ℝ) := by simp [A047278, hP0]
    rw [e]
    simp only [SequenceMachineLib.roundAway, if_pos (show (0 : ℝ) ≤ 1 by norm_num)]
    norm_num
  have hB1 : A047278 (1 + 1) = 2 := by
    have e : A047278 (1 + 1) = SequenceMachineLib.roundAway (2 : ℝ) := by simp [A047278, hP1]
    rw [e]
    simp only [SequenceMachineLib.roundAway, if_pos (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have hB2 : A047278 (2 + 1) = 6 := by
    have e : A047278 (2 + 1) = SequenceMachineLib.roundAway (6 : ℝ) := by simp [A047278, hP2]
    rw [e]
    simp only [SequenceMachineLib.roundAway, if_pos (show (0 : ℝ) ≤ 6 by norm_num)]
    norm_num
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> simp [hl0, hl1, hl2, hB0, hB1, hB2]
    · rw [ha_shift n (by omega), ih (n - 3) (by omega), hBshift n (by omega)]
