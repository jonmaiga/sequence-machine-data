import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-7+cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/3` -/
theorem A047234.P3492237135182369390.correct : A047234.P3492237135182369390.Spec := by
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
  have hA : ∀ k : ℕ, A047234 (k + 1) = A047234.P14533108991925136628.a k := by
    intro k
    rfl
  have hb0 : A047234.P14533108991925136628.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb1 : A047234.P14533108991925136628.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb2 : A047234.P14533108991925136628.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb3 : A047234.P14533108991925136628.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hstep : ∀ n : ℕ, 4 ≤ n →
      A047234.P14533108991925136628.a n =
        A047234.P14533108991925136628.a (n - 1) +
          A047234.P14533108991925136628.a (n - 3) -
            A047234.P14533108991925136628.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simp only [A047234.P14533108991925136628.a]
    rw [h]
    dsimp only
    rw [if_pos h1, if_pos h2, if_pos h3]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hA n]
    by_cases hn : n < 4
    · interval_cases n
      · rw [hb0]
        simp only [P3492237135182369390.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
          push_cast
          ring
        rw [e, hcos23, hsin23, hterm_pos]
        push_cast
        norm_num
      · rw [hb1]
        simp only [P3492237135182369390.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
          push_cast
          ring
        rw [e, hcos43, hsin43, hterm_neg]
        push_cast
        norm_num
      · rw [hb2]
        simp only [P3492237135182369390.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
          push_cast
          ring
        rw [e, Real.cos_two_pi, Real.sin_two_pi]
        push_cast
        norm_num
      · rw [hb3]
        simp only [P3492237135182369390.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hterm_pos]
        push_cast
        norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have ih3 := ih (m + 3) (by omega)
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [hA (m + 3)] at ih3
      rw [hA (m + 1)] at ih1
      rw [hA m] at ih0
      rw [hstep (m + 4) (by omega)]
      have e1 : m + 4 - 1 = m + 3 := by omega
      have e2 : m + 4 - 3 = m + 1 := by omega
      have e3 : m + 4 - 4 = m := by omega
      rw [e1, e2, e3]
      push_cast
      rw [← ih3, ← ih1, ← ih0]
      simp only [P3492237135182369390.a, SequenceMachineLib.memo_apply]
      have ep1 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
        push_cast
        ring
      have ep0 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
        push_cast
        ring
      rw [ep1, ep0, Real.cos_add_two_pi, Real.cos_add_two_pi,
        Real.sin_add_two_pi, Real.sin_add_two_pi]
      push_cast
      ring
