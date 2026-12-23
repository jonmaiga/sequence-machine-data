import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `8*(n+1)/3-3+cos(2*(n+1)*π/3)+5*sin(2*(n+1)*π/3)/(3*sqrt(3))` -/
theorem A047394.P12645704621404890562.correct : A047394.P12645704621404890562.Spec := by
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
  have hsne : Real.sqrt (3 : ℝ) ≠ 0 := by
    have hpos : 0 < Real.sqrt (3 : ℝ) := by positivity
    exact ne_of_gt hpos
  have hterm_pos : 5 * (Real.sqrt 3 / 2) / (3 * Real.sqrt 3) = 5 / 6 := by
    field_simp [hsne]; ring
  have hterm_neg : 5 * (-(Real.sqrt 3 / 2)) / (3 * Real.sqrt 3) = -5 / 6 := by
    field_simp [hsne]; ring
  have hb0 : A047394.P528486563902415208.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    exact h
  have hb1 : A047394.P528486563902415208.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    exact h
  have hb2 : A047394.P528486563902415208.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    exact h
  have hb3 : A047394.P528486563902415208.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    exact h
  have hb_step : ∀ n : ℕ, 4 ≤ n →
      A047394.P528486563902415208.a n =
      A047394.P528486563902415208.a (n - 1) +
      A047394.P528486563902415208.a (n - 3) -
      A047394.P528486563902415208.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    simp [h1, h2, h3] at h
    exact h
  have key : ∀ n : ℕ, (A047394.P528486563902415208.a n : ℝ) =
      ((8 * (n + 1) : ℚ) / 3 - 3 : ℝ) + Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) + 5 * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3) / (3 * Real.sqrt (3 : ℝ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hb0]
          have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos23, hsin23, hterm_pos]
          push_cast
          norm_num
        · rw [hb1]
          have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              4 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos43, hsin43, hterm_neg]
          push_cast
          norm_num
        · rw [hb2]
          have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi, Real.sin_two_pi]
          push_cast
          norm_num
        · rw [hb3]
          have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hterm_pos]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih0 := ih m (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih3 := ih (m + 3) (by omega)
        have hb := hb_step (m + 4) (by omega)
        have e1a : m + 4 - 1 = m + 3 := by omega
        have e2a : m + 4 - 3 = m + 1 := by omega
        have e3a : m + 4 - 4 = m := by omega
        simp only [e1a, e2a, e3a] at hb
        rw [hb]
        simp only [Int.cast_add, Int.cast_sub]
        rw [ih3, ih1, ih0]
        have ep1 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep2 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [ep1, ep2, Real.cos_add_two_pi, Real.cos_add_two_pi,
          Real.sin_add_two_pi, Real.sin_add_two_pi]
        push_cast
        ring
  have hkey := key n
  simpa [P12645704621404890562.a, A047394] using hkey.symm
