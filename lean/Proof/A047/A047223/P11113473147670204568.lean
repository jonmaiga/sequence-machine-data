import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(15*(n+1)-12-6*cos(2*(n+1)*π/3)+2*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047223.P11113473147670204568.correct : A047223.P11113473147670204568.Spec := by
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
  have hterm_pos : 2 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 := by
    calc 2 * Real.sqrt 3 * (Real.sqrt 3 / 2) = Real.sqrt 3 * Real.sqrt 3 := by ring
      _ = 3 := hss
  have hterm_neg : 2 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -3 := by
    calc 2 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = -3 := by rw [hss]
  have hf0 : ⌊(((0 : ℕ) : ℚ) / 3)⌋ = (0 : ℤ) := by simp
  have hf1 : ⌊(((1 : ℕ) : ℚ) / 3)⌋ = (0 : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨by norm_num, by norm_num⟩
  have hf2 : ⌊(((2 : ℕ) : ℚ) / 3)⌋ = (0 : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨by norm_num, by norm_num⟩
  have key : ∀ n : ℕ,
      (((15 * (n + 1) : ℤ) - 12 : ℝ) - 6 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) +
        2 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9 =
      ((2 * ⌊(n : ℚ) / 3⌋ + (n + 1 : ℤ) : ℤ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos23, hsin23, hterm_pos, hf0]
          push_cast
          norm_num
        · have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              4 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos43, hsin43, hterm_neg, hf1]
          push_cast
          norm_num
        · have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi, Real.sin_two_pi, hf2]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have ih0 := ih m (by omega)
        have ep : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have efloor : ⌊(((m + 3 : ℕ) : ℚ) / 3)⌋ = ⌊((m : ℚ) / 3)⌋ + 1 := by
          have earg : (((m + 3 : ℕ) : ℚ) / 3) = ((m : ℚ) / 3) + 1 := by
            push_cast
            ring
          rw [earg, Int.floor_add_one]
        rw [ep, Real.cos_add_two_pi, Real.sin_add_two_pi, efloor]
        push_cast at ih0 ⊢
        linear_combination ih0
  simpa [P11113473147670204568.a, A047223, A047223.P7534616584620956338.a] using key n
