import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[xor(1, A010872(n))]+n` -/
theorem A047278.P14303310232448257012.correct : A047278.P14303310232448257012.Spec := by
  intro n
  have hR0 : P9168122148482022948.a 0 = 1 := by
    have hang : ((2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3) = Real.pi - Real.pi / 3 := by
      push_cast
      ring
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 :=
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hterm : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
      have e : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) =
          2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      rw [e, hs]
      norm_num
    simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply, hang,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three, hterm]
    norm_num
  have hR1 : P9168122148482022948.a 1 = 2 := by
    have hang : ((2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3) = Real.pi / 3 + Real.pi := by
      push_cast
      ring
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 :=
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hterm : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
      have e : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) =
          -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
      rw [e, hs]
      norm_num
    simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply, hang,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three, hterm]
    norm_num
  have hR2 : P9168122148482022948.a 2 = 6 := by
    have hang : ((2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3) = 2 * Real.pi := by
      push_cast
      ring
    simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply, hang,
      Real.cos_two_pi, Real.sin_two_pi]
    norm_num
  have hstepR : ∀ k : ℕ, P9168122148482022948.a (k + 3) =
      P9168122148482022948.a k + 7 := by
    intro k
    have hang : ((2 * ((k + 3) + 1) : ℝ) * Real.pi / 3) =
        ((2 * (k + 1) : ℝ) * Real.pi / 3) + 2 * Real.pi := by
      push_cast
      ring
    simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply]
    push_cast
    rw [hang, Real.cos_add_two_pi, Real.sin_add_two_pi]
    ring
  have hpos : ∀ k : ℕ, 0 ≤ P9168122148482022948.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> simp [hR0, hR1, hR2] <;> norm_num
      · push_neg at hk
        have hik := ih (k - 3) (by omega)
        have e : k - 3 + 3 = k := by omega
        rw [← e, hstepR (k - 3)]
        linarith
  have hf : ∀ j : ℕ, P14303310232448257012.f1 j =
      Int.xor 1 (((j % 3 : ℕ)) : ℤ) := by
    intro j
    simp [P14303310232448257012.f1, A010872,
      A010872.P9752549328412734763.a]
  have hf0 : P14303310232448257012.f1 0 = 1 := by
    rw [hf 0]
    decide
  have hf1 : P14303310232448257012.f1 1 = 0 := by
    rw [hf 1]
    decide
  have hf2 : P14303310232448257012.f1 2 = 3 := by
    rw [hf 2]
    decide
  have h3sum : ∀ k : ℕ, P14303310232448257012.f1 (k + 1) +
      P14303310232448257012.f1 (k + 2) + P14303310232448257012.f1 (k + 3) = 4 := by
    intro k
    have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
      have h := Nat.mod_lt k (show 0 < 3 by norm_num)
      omega
    rcases hm with hm | hm | hm
    · have h1 : (k + 1) % 3 = 1 := by omega
      have h2 : (k + 2) % 3 = 2 := by omega
      have h3 : (k + 3) % 3 = 0 := by omega
      rw [hf (k + 1), hf (k + 2), hf (k + 3), h1, h2, h3]
      decide
    · have h1 : (k + 1) % 3 = 2 := by omega
      have h2 : (k + 2) % 3 = 0 := by omega
      have h3 : (k + 3) % 3 = 1 := by omega
      rw [hf (k + 1), hf (k + 2), hf (k + 3), h1, h2, h3]
      decide
    · have h1 : (k + 1) % 3 = 0 := by omega
      have h2 : (k + 2) % 3 = 1 := by omega
      have h3 : (k + 3) % 3 = 2 := by omega
      rw [hf (k + 1), hf (k + 2), hf (k + 3), h1, h2, h3]
      decide
  have hinc : ∀ k : ℕ, P14303310232448257012.a (k + 1) =
      P14303310232448257012.a k + (P14303310232448257012.f1 (k + 1) + 1) := by
    intro k
    simp only [P14303310232448257012.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    push_cast
    ring
  have ha_step : ∀ k : ℕ, P14303310232448257012.a (k + 3) =
      P14303310232448257012.a k + 7 := by
    intro k
    have h1 := hinc (k + 2)
    have h2 := hinc (k + 1)
    have h3 := hinc k
    rw [show k + 2 + 1 = k + 3 by omega] at h1
    rw [show k + 1 + 1 = k + 2 by omega] at h2
    have hs := h3sum k
    linarith
  have hAstep : ∀ k : ℕ, A047278 (k + 3 + 1) =
      A047278 (k + 1) + 7 := by
    intro k
    have hk := hpos k
    have hk7 : (0 : ℝ) ≤ P9168122148482022948.a k + 7 := by linarith
    simp only [A047278]
    rw [show k + 3 + 1 - 1 = k + 3 by omega, show k + 1 - 1 = k by omega,
      hstepR k]
    simp only [SequenceMachineLib.roundAway, if_pos hk7, if_pos hk]
    have ef : P9168122148482022948.a k + 7 + 1 / 2 =
        (P9168122148482022948.a k + 1 / 2) + (((7 : ℤ)) : ℝ) := by
      push_cast
      ring
    rw [ef, Int.floor_add_intCast]
  have hr1 : SequenceMachineLib.roundAway (1 : ℝ) = 1 := by
    simp only [SequenceMachineLib.roundAway, if_pos (show (0 : ℝ) ≤ 1 by norm_num)]
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have hr2 : SequenceMachineLib.roundAway (2 : ℝ) = 2 := by
    simp only [SequenceMachineLib.roundAway, if_pos (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have hr6 : SequenceMachineLib.roundAway (6 : ℝ) = 6 := by
    simp only [SequenceMachineLib.roundAway, if_pos (show (0 : ℝ) ≤ 6 by norm_num)]
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have ha0 : P14303310232448257012.a 0 = 1 := by
    simp [P14303310232448257012.a, Finset.sum_range_succ, hf0]
  have ha1 : P14303310232448257012.a 1 = 2 := by
    simp [P14303310232448257012.a, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P14303310232448257012.a 2 = 6 := by
    simp [P14303310232448257012.a, Finset.sum_range_succ, hf0, hf1, hf2]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 3
    · interval_cases n
      · rw [ha0]
        simp [A047278, hR0, hr1] <;> norm_num
      · rw [ha1]
        simp [A047278, hR1, hr2] <;> norm_num
      · rw [ha2]
        simp [A047278, hR2, hr6] <;> norm_num
    · push_neg at hn
      have hin := ih (n - 3) (by omega)
      have e : n - 3 + 3 = n := by omega
      rw [← e, ha_step (n - 3), hAstep (n - 3), hin]
