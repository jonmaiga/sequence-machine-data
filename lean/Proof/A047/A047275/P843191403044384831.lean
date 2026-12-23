import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-21+12*cos(2*(n+1)*π/3)+4*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047275.P843191403044384831.correct : A047275.P843191403044384831.Spec := by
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
  have hterm_pos : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 6 := by
    calc 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) := by ring
      _ = 6 := by rw [hss]; norm_num
  have hterm_neg : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -6 := by
    calc 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ))) := by ring
      _ = -6 := by rw [hss]; norm_num
  have hb0 : A047275.P5945346147382635457.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [A047275.P5945346147382635457.a] using h
  have hb1 : A047275.P5945346147382635457.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [A047275.P5945346147382635457.a] using h
  have hb2 : A047275.P5945346147382635457.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [A047275.P5945346147382635457.a] using h
  have hb3 : A047275.P5945346147382635457.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [A047275.P5945346147382635457.a] using h
  have hrec : ∀ k : ℕ, 4 ≤ k → A047275.P5945346147382635457.a k = A047275.P5945346147382635457.a (k - 1) + A047275.P5945346147382635457.a (k - 3) - A047275.P5945346147382635457.a (k - 4) := by
    intro k hk
    have h1 : k - 1 < k := by omega
    have h2 : k - 3 < k := by omega
    have h3 : k - 4 < k := by omega
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    simpa [A047275.P5945346147382635457.a, h1, h2, h3] using h
  have key : ∀ n : ℕ,
      (((21 * (n + 1) : ℤ) - 21 : ℝ) + 12 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) + 4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9 =
      (A047275.P5945346147382635457.a n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos23, hsin23, hterm_pos, hb0]
          push_cast
          norm_num
        · have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos43, hsin43, hterm_neg, hb1]
          push_cast
          norm_num
        · have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi, Real.sin_two_pi, hb2]
          push_cast
          norm_num
        · have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hterm_pos, hb3]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih0 := ih m (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih3 := ih (m + 3) (by omega)
        have ep3 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep4 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [ep3, Real.cos_add_two_pi, Real.sin_add_two_pi] at ih3
        rw [ep4, Real.cos_add_two_pi, Real.sin_add_two_pi]
        rw [hrec (m + 4) (by omega)]
        rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        push_cast at ih0 ih1 ih3 ⊢
        linear_combination ih3 + ih1 - ih0
  simpa [P843191403044384831.a, A047275, A047275.P5945346147382635457.a] using key n
