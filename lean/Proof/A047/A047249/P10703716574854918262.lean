import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*(n+1)-cos(2*(n+1)*π/3)+sin(2*(n+1)*π/3)/sqrt(3)` -/
theorem A047249.P10703716574854918262.correct : A047249.P10703716574854918262.Spec := by
  intro n
  have hs_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs_ne : Real.sqrt (3 : ℝ) ≠ 0 := hs_pos.ne'
  have hdiv_pos : (Real.sqrt 3 / 2) / Real.sqrt 3 = 1 / 2 := by
    have e : (Real.sqrt 3 / 2) / Real.sqrt 3 = (1 / 2) * (Real.sqrt 3 / Real.sqrt 3) := by ring
    rw [e, div_self hs_ne]
    ring
  have hdiv_neg : (-(Real.sqrt 3 / 2)) / Real.sqrt 3 = -(1 / 2) := by
    have e : (-(Real.sqrt 3 / 2)) / Real.sqrt 3 = (-(1 / 2)) * (Real.sqrt 3 / Real.sqrt 3) := by ring
    rw [e, div_self hs_ne]
    ring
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
  have hb0 : A047249.P13199548698468958868.a 0 = 3 := by
    show SequenceMachineLib.rec ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 3
    rw [SequenceMachineLib.rec_of_lt _ _ (show 0 < ([3, 4, 5, 9] : List ℤ).length by simp)]
    decide
  have hb1 : A047249.P13199548698468958868.a 1 = 4 := by
    show SequenceMachineLib.rec ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 4
    rw [SequenceMachineLib.rec_of_lt _ _ (show 1 < ([3, 4, 5, 9] : List ℤ).length by simp)]
    decide
  have hb2 : A047249.P13199548698468958868.a 2 = 5 := by
    show SequenceMachineLib.rec ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
    rw [SequenceMachineLib.rec_of_lt _ _ (show 2 < ([3, 4, 5, 9] : List ℤ).length by simp)]
    decide
  have hb3 : A047249.P13199548698468958868.a 3 = 9 := by
    show SequenceMachineLib.rec ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 9
    rw [SequenceMachineLib.rec_of_lt _ _ (show 3 < ([3, 4, 5, 9] : List ℤ).length by simp)]
    decide
  have hb_step : ∀ n : ℕ, 4 ≤ n →
      A047249.P13199548698468958868.a n =
        A047249.P13199548698468958868.a (n - 1) +
          A047249.P13199548698468958868.a (n - 3) -
          A047249.P13199548698468958868.a (n - 4) := by
    intro n hn
    show SequenceMachineLib.rec ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
      SequenceMachineLib.rec ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
        SequenceMachineLib.rec ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
        SequenceMachineLib.rec ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4)
    rw [SequenceMachineLib.rec_of_le _ _ (show ([3, 4, 5, 9] : List ℤ).length ≤ n by simpa using hn)]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)]
  have hAall : ∀ m : ℕ, A047249 (m + 1) =
      A047249.P13199548698468958868.a m := by
    intro m
    show A047249.P13199548698468958868.a (m + 1 - 1) =
      A047249.P13199548698468958868.a m
    rw [Nat.add_sub_cancel]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hAall n]
    simp only [P10703716574854918262.a, SequenceMachineLib.memo_apply]
    by_cases hn : n < 4
    · interval_cases n
      · rw [hb0]
        have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
          push_cast
          ring
        rw [e, hcos23, hsin23, hdiv_pos]
        push_cast
        norm_num
      · rw [hb1]
        have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
          push_cast
          ring
        rw [e, hcos43, hsin43, hdiv_neg]
        push_cast
        norm_num
      · rw [hb2]
        have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
          push_cast
          ring
        rw [e, Real.cos_two_pi, Real.sin_two_pi]
        push_cast
        norm_num
      · rw [hb3]
        have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 = 8 * Real.pi / 3 := by
          push_cast
          ring
        have e2 : (8 : ℝ) * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by ring
        rw [e, e2, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hdiv_pos]
        push_cast
        norm_num
    · have hn4 : 4 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      rw [hAall (n - 1)] at ih1
      rw [hAall (n - 3)] at ih3
      rw [hAall (n - 4)] at ih4
      simp only [P10703716574854918262.a, SequenceMachineLib.memo_apply] at ih1 ih3 ih4
      rw [hb_step n hn4]
      push_cast
      rw [← ih1, ← ih3, ← ih4]
      have c1 : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
        have hnat : n - 1 + 1 = n := by omega
        have hreal : (((n - 1 : ℕ) : ℝ)) + 1 = (n : ℝ) := by exact_mod_cast hnat
        linarith
      have c3 : (((n - 3 : ℕ) : ℝ)) = (n : ℝ) - 3 := by
        have hnat : n - 3 + 3 = n := by omega
        have hreal : (((n - 3 : ℕ) : ℝ)) + 3 = (n : ℝ) := by exact_mod_cast hnat
        linarith
      have c4 : (((n - 4 : ℕ) : ℝ)) = (n : ℝ) - 4 := by
        have hnat : n - 4 + 4 = n := by omega
        have hreal : (((n - 4 : ℕ) : ℝ)) + 4 = (n : ℝ) := by exact_mod_cast hnat
        linarith
      have e_n3 : 2 * ((n : ℝ) + 1) * Real.pi / 3 =
          2 * (((n - 3 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
        rw [c3]
        ring
      have e_14 : 2 * (((n - 1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          2 * (((n - 4 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
        rw [c1, c4]
        ring
      rw [e_n3, e_14]
      simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [c1, c3, c4]
      ring
