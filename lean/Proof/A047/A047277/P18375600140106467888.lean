import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*(n+1)/3-2+cos(2*(n+1)*π/3)+sin(2*(n+1)*π/3)/(3*sqrt(3))` -/
theorem A047277.P18375600140106467888.correct : A047277.P18375600140106467888.Spec := by
  intro n
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have e : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have e : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
  have hspos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hspos
  have hden_ne : (3 : ℝ) * Real.sqrt 3 ≠ 0 := mul_ne_zero (by norm_num) hsqrt_ne
  have hterm_pos : (Real.sqrt 3 / 2) / (3 * Real.sqrt 3) = 1 / 6 := by
    rw [div_eq_iff hden_ne]
    ring
  have hterm_neg : (-(Real.sqrt 3 / 2)) / (3 * Real.sqrt 3) = -1 / 6 := by
    rw [div_eq_iff hden_ne]
    ring
  have hr0 : P1341365108916588062.a 0 = 0 := by
    have e := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [P1341365108916588062.a] using e
  have hr1 : P1341365108916588062.a 1 = 2 := by
    have e := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [P1341365108916588062.a] using e
  have hr2 : P1341365108916588062.a 2 = 6 := by
    have e := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [P1341365108916588062.a] using e
  have hr3 : P1341365108916588062.a 3 = 7 := by
    have e := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [P1341365108916588062.a] using e
  have hc0 : P18375600140106467888.a 0 = 0 := by
    simp only [P18375600140106467888.a, SequenceMachineLib.memo_apply]
    have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
      push_cast
      ring
    rw [e, hcos23, hsin23, hterm_pos]
    push_cast
    norm_num
  have hc1 : P18375600140106467888.a 1 = 2 := by
    simp only [P18375600140106467888.a, SequenceMachineLib.memo_apply]
    have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
      push_cast
      ring
    rw [e, hcos43, hsin43, hterm_neg]
    push_cast
    norm_num
  have hc2 : P18375600140106467888.a 2 = 6 := by
    simp only [P18375600140106467888.a, SequenceMachineLib.memo_apply]
    have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
      push_cast
      ring
    rw [e, Real.cos_two_pi, Real.sin_two_pi]
    push_cast
    norm_num
  have hc3 : P18375600140106467888.a 3 = 7 := by
    simp only [P18375600140106467888.a, SequenceMachineLib.memo_apply]
    have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        2 * Real.pi / 3 + 2 * Real.pi := by
      push_cast
      ring
    rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hterm_pos]
    push_cast
    norm_num
  have hstep : ∀ m : ℕ, P1341365108916588062.a (m + 4) =
      P1341365108916588062.a (m + 3) + P1341365108916588062.a (m + 1) -
        P1341365108916588062.a m := by
    intro m
    have e := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4)
      (by show (4 : ℕ) ≤ m + 4; omega)
    have h1 : m + 3 < m + 4 := by omega
    have h2 : m + 1 < m + 4 := by omega
    have h3 : m < m + 4 := by omega
    have s1 : m + 4 - 1 = m + 3 := by omega
    have s2 : m + 4 - 3 = m + 1 := by omega
    have s3 : m + 4 - 4 = m := by omega
    simpa [P1341365108916588062.a, s1, s2, s3, h1, h2, h3] using e
  have hclosed_step : ∀ m : ℕ, P18375600140106467888.a (m + 4) =
      P18375600140106467888.a (m + 3) + P18375600140106467888.a (m + 1) -
        P18375600140106467888.a m := by
    intro m
    have ep1 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
      push_cast
      ring
    have ep2 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
      push_cast
      ring
    simp only [P18375600140106467888.a, SequenceMachineLib.memo_apply]
    rw [ep1, ep2, Real.cos_add_two_pi, Real.cos_add_two_pi,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
    push_cast
    ring
  have key : ∀ n : ℕ, P18375600140106467888.a n =
      ((P1341365108916588062.a n : ℤ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hc0, hr0]
          norm_num
        · rw [hc1, hr1]
          norm_num
        · rw [hc2, hr2]
          norm_num
        · rw [hc3, hr3]
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        rw [hclosed_step m, hstep m]
        push_cast
        rw [ih (m + 3) (by omega), ih (m + 1) (by omega), ih m (by omega)]
  simpa [A047277] using key n
