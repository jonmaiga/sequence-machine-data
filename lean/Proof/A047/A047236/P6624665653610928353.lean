import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-5-cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/3` -/
theorem A047236.P6624665653610928353.correct : A047236.P6624665653610928353.Spec := by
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
  have hss : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hterm_pos : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
    linear_combination hss / 2
  have hterm_neg : Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -3 / 2 := by
    linear_combination -hss / 2
  have key : ∀ n : ℕ, P6624665653610928353.a n =
      (A047236.P292911758985986532.a n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have ha0 : A047236.P292911758985986532.a 0 = 1 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
            simpa [A047236.P292911758985986532.a] using h
          have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
            push_cast
            ring
          simp only [P6624665653610928353.a, SequenceMachineLib.memo_apply]
          rw [ha0, e, hcos23, hsin23, hterm_pos]
          push_cast
          norm_num
        · have ha1 : A047236.P292911758985986532.a 1 = 2 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
            simpa [A047236.P292911758985986532.a] using h
          have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
            push_cast
            ring
          simp only [P6624665653610928353.a, SequenceMachineLib.memo_apply]
          rw [ha1, e, hcos43, hsin43, hterm_neg]
          push_cast
          norm_num
        · have ha2 : A047236.P292911758985986532.a 2 = 4 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
            simpa [A047236.P292911758985986532.a] using h
          have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
            push_cast
            ring
          simp only [P6624665653610928353.a, SequenceMachineLib.memo_apply]
          rw [ha2, e, Real.cos_two_pi, Real.sin_two_pi]
          push_cast
          norm_num
        · have ha3 : A047236.P292911758985986532.a 3 = 7 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
            simpa [A047236.P292911758985986532.a] using h
          have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          simp only [P6624665653610928353.a, SequenceMachineLib.memo_apply]
          rw [ha3, e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hterm_pos]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih3 := ih (m + 3) (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        have ha_step : A047236.P292911758985986532.a (m + 4) =
            A047236.P292911758985986532.a (m + 3) +
            A047236.P292911758985986532.a (m + 1) -
            A047236.P292911758985986532.a m := by
          have hlen : ([1, 2, 4, 7] : List ℤ).length ≤ m + 4 := by
            show (4 : ℕ) ≤ m + 4
            omega
          have h := SequenceMachineLib.rec_of_le ([1, 2, 4, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4) hlen
          have h1 : m + 4 - 1 < m + 4 := by omega
          have h3 : m + 4 - 3 < m + 4 := by omega
          have h4 : m + 4 - 4 < m + 4 := by omega
          have e1 : m + 4 - 1 = m + 3 := by omega
          have e3 : m + 4 - 3 = m + 1 := by omega
          have e4 : m + 4 - 4 = m := by omega
          simpa [A047236.P292911758985986532.a, h1, h3, h4, e1, e3, e4] using h
        have hcast : ((A047236.P292911758985986532.a (m + 3) +
            A047236.P292911758985986532.a (m + 1) -
            A047236.P292911758985986532.a m : ℤ) : ℝ) =
            (A047236.P292911758985986532.a (m + 3) : ℝ) +
            (A047236.P292911758985986532.a (m + 1) : ℝ) -
            (A047236.P292911758985986532.a m : ℝ) := by
          push_cast
          ring
        have ecos1 : Real.cos (2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.cos (2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi]
        have esin1 : Real.sin (2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.sin_add_two_pi]
        have ecos2 : Real.cos (2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.cos (2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi]
        have esin2 : Real.sin (2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.sin_add_two_pi]
        simp only [P6624665653610928353.a, SequenceMachineLib.memo_apply] at ih3 ih1 ih0 ⊢
        rw [ha_step, hcast, ← ih3, ← ih1, ← ih0, ecos1, esin1, ecos2, esin2]
        push_cast
        ring
  simpa [A047236] using key n
