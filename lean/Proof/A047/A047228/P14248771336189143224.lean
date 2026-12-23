import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*(n+1)-1-cos(2*(n+1)*π/3)+sin(2*(n+1)*π/3)/sqrt(3)` -/
theorem A047228.P14248771336189143224.correct : A047228.P14248771336189143224.Spec := by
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
  have hs_pos : (0 : ℝ) < Real.sqrt (3 : ℝ) :=
    Real.sqrt_pos_of_pos (by norm_num)
  have hs_ne : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hdiv : (Real.sqrt (3 : ℝ) / 2) / Real.sqrt 3 = 1 / 2 := by
    calc (Real.sqrt (3 : ℝ) / 2) / Real.sqrt 3 =
          (1 / 2 : ℝ) * (Real.sqrt 3 / Real.sqrt 3) := by ring
      _ = 1 / 2 := by rw [div_self hs_ne]; ring
  have hdiv_neg : (-(Real.sqrt (3 : ℝ) / 2)) / Real.sqrt 3 = -(1 / 2 : ℝ) := by
    calc (-(Real.sqrt (3 : ℝ) / 2)) / Real.sqrt 3 =
          -((Real.sqrt (3 : ℝ) / 2) / Real.sqrt 3) := by ring
      _ = -(1 / 2 : ℝ) := by rw [hdiv]
  have hb0 : A047228.P104193079783604670.a 0 = 2 := by
    unfold A047228.P104193079783604670.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb1 : A047228.P104193079783604670.a 1 = 3 := by
    unfold A047228.P104193079783604670.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb2 : A047228.P104193079783604670.a 2 = 4 := by
    unfold A047228.P104193079783604670.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb3 : A047228.P104193079783604670.a 3 = 8 := by
    unfold A047228.P104193079783604670.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hstep : ∀ m : ℕ, A047228.P104193079783604670.a (m + 4) =
      A047228.P104193079783604670.a (m + 3) + A047228.P104193079783604670.a (m + 1) -
      A047228.P104193079783604670.a m := by
    intro m
    have hlen : ([2, 3, 4, 8] : List ℤ).length ≤ m + 4 := by
      show 4 ≤ m + 4
      omega
    have hrec := SequenceMachineLib.rec_of_le ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    unfold A047228.P104193079783604670.a
    rw [hrec]
    simp [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega,
      show m + 1 < m + 4 by omega, show m < m + 4 by omega]
  have key : ∀ n : ℕ,
      (((2 * (n + 1) : ℤ) - 1 : ℝ) - Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) +
        Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3) / Real.sqrt (3 : ℝ)) =
      ((A047228.P104193079783604670.a n : ℤ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos23, hsin23, hdiv, hb0]
          push_cast
          norm_num
        · have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              4 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos43, hsin43, hdiv_neg, hb1]
          push_cast
          norm_num
        · have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi, Real.sin_two_pi, hb2]
          push_cast
          norm_num
        · have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hdiv, hb3]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih0 := ih m (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih3 := ih (m + 3) (by omega)
        have hstep_real : ((A047228.P104193079783604670.a (m + 4) : ℤ) : ℝ) =
            ((A047228.P104193079783604670.a (m + 3) : ℤ) : ℝ) +
            ((A047228.P104193079783604670.a (m + 1) : ℤ) : ℝ) -
            ((A047228.P104193079783604670.a m : ℤ) : ℝ) := by
          rw [hstep m]
          push_cast
          ring
        have ep3 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep4 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [hstep_real, ← ih3, ← ih1, ← ih0, ep4, ep3,
          Real.cos_add_two_pi, Real.sin_add_two_pi,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
        push_cast
        ring
  unfold P14248771336189143224.a
  simp only [SequenceMachineLib.memo_apply]
  exact key n
