import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*(n+1)-2+cos(2*(n+1)*π/3)+sin(2*(n+1)*π/3)/sqrt(3)` -/
theorem A047266.P7540123456262689507.correct : A047266.P7540123456262689507.Spec := by
  intro n
  have hspos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hsne : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt hspos
  have hdivpos : Real.sqrt (3 : ℝ) / 2 / Real.sqrt 3 = 1 / 2 := by
    calc Real.sqrt (3 : ℝ) / 2 / Real.sqrt 3
        = (1 / 2) * (Real.sqrt 3 / Real.sqrt 3) := by ring
      _ = 1 / 2 := by rw [div_self hsne]; ring
  have hdivneg : (-(Real.sqrt (3 : ℝ) / 2)) / Real.sqrt 3 = -1 / 2 := by
    calc (-(Real.sqrt (3 : ℝ) / 2)) / Real.sqrt 3
        = -((1 / 2) * (Real.sqrt 3 / Real.sqrt 3)) := by ring
      _ = -1 / 2 := by rw [div_self hsne]; ring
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
  have key : ∀ n : ℕ,
      ((A047266.P2940400626504877787.a n : ℤ) : ℝ) =
        ((2 * (n + 1) : ℤ) - 2 : ℝ) +
          Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) +
          Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3) / Real.sqrt (3 : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have hb : A047266.P2940400626504877787.a 0 = 0 := by
            have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 5, 6]
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
            simpa [A047266.P2940400626504877787.a] using h
          have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 := by
            push_cast
            ring
          rw [hb, e, hcos23, hsin23, hdivpos]
          push_cast
          norm_num
        · have hb : A047266.P2940400626504877787.a 1 = 1 := by
            have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 5, 6]
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
            simpa [A047266.P2940400626504877787.a] using h
          have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              4 * Real.pi / 3 := by
            push_cast
            ring
          rw [hb, e, hcos43, hsin43, hdivneg]
          push_cast
          norm_num
        · have hb : A047266.P2940400626504877787.a 2 = 5 := by
            have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 5, 6]
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
            simpa [A047266.P2940400626504877787.a] using h
          have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi := by
            push_cast
            ring
          rw [hb, e, Real.cos_two_pi, Real.sin_two_pi, zero_div]
          push_cast
          norm_num
        · have hb : A047266.P2940400626504877787.a 3 = 6 := by
            have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 5, 6]
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
            simpa [A047266.P2940400626504877787.a] using h
          have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [hb, e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hdivpos]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have hb : A047266.P2940400626504877787.a (m + 4) =
            A047266.P2940400626504877787.a (m + 3) +
              A047266.P2940400626504877787.a (m + 1) -
              A047266.P2940400626504877787.a m := by
          have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 5, 6]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4)
            (by simp only [List.length_cons, List.length_nil]; omega)
          simpa [A047266.P2940400626504877787.a,
            show m + 4 - 1 = m + 3 by omega,
            show m + 4 - 3 = m + 1 by omega,
            show m + 4 - 4 = m by omega,
            show m + 3 < m + 4 by omega,
            show m + 1 < m + 4 by omega,
            show m < m + 4 by omega] using h
        have ih0 := ih m (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih3 := ih (m + 3) (by omega)
        have ep4 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep3 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [hb]
        simp only [Int.cast_add, Int.cast_sub]
        rw [ih0, ih1, ih3, ep4, ep3]
        simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
        push_cast
        ring
  simpa [P7540123456262689507.a, A047266] using (key n).symm
