import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-5-cos(2*(n+1)*π/3)-sqrt(3)*sin(2*(n+1)*π/3))/3` -/
theorem A047231.P10065060002491610925.correct : A047231.P10065060002491610925.Spec := by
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
    rw [show Real.sqrt 3 * (Real.sqrt 3 / 2) = (Real.sqrt 3 * Real.sqrt 3) / 2 by ring, hss]
  have hterm_neg : Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(3 / 2 : ℝ) := by
    rw [show Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -((Real.sqrt 3 * Real.sqrt 3) / 2) by ring, hss]
  have hb0 : A047231.P5841339266927411318.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047231.P5841339266927411318.a] using h
  have hb1 : A047231.P5841339266927411318.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047231.P5841339266927411318.a] using h
  have hb2 : A047231.P5841339266927411318.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047231.P5841339266927411318.a] using h
  have hb3 : A047231.P5841339266927411318.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047231.P5841339266927411318.a] using h
  have hbrec : ∀ k : ℕ, 4 ≤ k →
      A047231.P5841339266927411318.a k =
        A047231.P5841339266927411318.a (k - 1) + A047231.P5841339266927411318.a (k - 3) -
          A047231.P5841339266927411318.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [A047231.P5841339266927411318.a, h1, h3, h4] using h
  have hshift : ∀ n : ℕ, A047231.P5841339266927411318.a (n + 3) =
      A047231.P5841339266927411318.a n + 6 := by
    intro n
    induction n with
    | zero =>
      show A047231.P5841339266927411318.a 3 = A047231.P5841339266927411318.a 0 + 6
      rw [hb3, hb0]
      norm_num
    | succ n ih =>
      have hrec := hbrec (n + 4) (by omega)
      have e1 : n + 4 - 1 = n + 3 := by omega
      have e3 : n + 4 - 3 = n + 1 := by omega
      have e4 : n + 4 - 4 = n := by omega
      rw [e1, e3, e4] at hrec
      show A047231.P5841339266927411318.a (n + 4) =
        A047231.P5841339266927411318.a (n + 1) + 6
      rw [hrec, ih]
      ring
  have key : ∀ n : ℕ,
      (((6 * (n + 1) : ℤ) - 5 : ℝ) - Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) -
        Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 3 =
      ((A047231.P5841339266927411318.a n : ℤ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos23, hsin23, hterm_pos, hb0]
          push_cast
          norm_num
        · have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              4 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos43, hsin43, hterm_neg, hb1]
          push_cast
          norm_num
        · have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi, Real.sin_two_pi, hb2]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have ih0 := ih m (by omega)
        have ep : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [ep, Real.cos_add_two_pi, Real.sin_add_two_pi, hshift m]
        push_cast at ih0 ⊢
        linear_combination ih0
  simpa [P10065060002491610925.a, A047231] using key n
