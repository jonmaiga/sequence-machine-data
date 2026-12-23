import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-30-6*cos(2*(n+1)*π/3)+4*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047357.P1133837841518500189.correct : A047357.P1133837841518500189.Spec := by
  intro n
  have hA : ∀ k : ℕ, (A047357 (k + 1) : ℝ) =
      ((P4875298562657142387.a k : ℤ) : ℝ) := by
    intro k
    show ((P4875298562657142387.a (k + 1 - 1) : ℤ) : ℝ) =
      ((P4875298562657142387.a k : ℤ) : ℝ)
    rw [Nat.add_sub_cancel]
  have hdef : ∀ m : ℕ, P1133837841518500189.a m =
      (((21 * (m + 1) : ℤ) - 30 : ℝ) -
        6 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) +
        4 * Real.sqrt (3 : ℝ) *
          Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro m
    rfl
  have hcos_per : ∀ (t : ℕ) (x : ℝ),
      Real.cos (x + (t : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) =
          (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsin_per : ∀ (t : ℕ) (x : ℝ),
      Real.sin (x + (t : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) =
          (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.sin_add_two_pi, ih]
  have hcos23 : Real.cos (2 * Real.pi / 3) = (-(1 / 2) : ℝ) := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = (-(1 / 2) : ℝ) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    ring
  have hs3 : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hterm_pos : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 6 := by
    calc 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) := by ring
      _ = 6 := by rw [hs3]; norm_num
  have hterm_neg : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -6 := by
    calc 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -(2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ))) := by ring
      _ = -6 := by rw [hs3]; norm_num
  have hR0 : P4875298562657142387.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    exact h
  have hR1 : P4875298562657142387.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    exact h
  have hR2 : P4875298562657142387.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    exact h
  have hR3 : P4875298562657142387.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    exact h
  have hstepR : ∀ m : ℕ, P4875298562657142387.a (m + 4) =
      P4875298562657142387.a (m + 3) + P4875298562657142387.a (m + 1) -
        P4875298562657142387.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4) (by
        have hl : ([0, 1, 3, 7] : List ℤ).length = 4 := rfl
        omega)
    have h1 : m + 3 < m + 4 := by omega
    have h2 : m + 1 < m + 4 := by omega
    have h3 : m < m + 4 := by omega
    simp only [show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega] at h
    rw [if_pos h1, if_pos h2, if_pos h3] at h
    exact h
  have hFstep : ∀ m : ℕ, P1133837841518500189.a (m + 4) =
      P1133837841518500189.a (m + 3) + P1133837841518500189.a (m + 1) -
        P1133837841518500189.a m := by
    intro m
    have hc1 : Real.cos (2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.cos (2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
      have e : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          (2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) +
            ((1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hcos_per 1]
    have hs1 : Real.sin (2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.sin (2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
      have e : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          (2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) +
            ((1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hsin_per 1]
    have hc2 : Real.cos (2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.cos (2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3) := by
      have e : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          (2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3) +
            ((1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hcos_per 1]
    have hs2 : Real.sin (2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.sin (2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3) := by
      have e : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          (2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3) +
            ((1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hsin_per 1]
    rw [hdef (m + 4), hdef (m + 3), hdef (m + 1), hdef m, hc1, hs1, hc2, hs2]
    push_cast
    ring
  have hb0 : P1133837841518500189.a 0 =
      ((P4875298562657142387.a 0 : ℤ) : ℝ) := by
    rw [hdef 0, hR0]
    have eang : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
      push_cast
      ring
    rw [eang, hcos23, hsin23, hterm_pos]
    push_cast
    ring
  have hb1 : P1133837841518500189.a 1 =
      ((P4875298562657142387.a 1 : ℤ) : ℝ) := by
    rw [hdef 1, hR1]
    have eang : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
      push_cast
      ring
    rw [eang, hcos43, hsin43, hterm_neg]
    push_cast
    ring
  have hb2 : P1133837841518500189.a 2 =
      ((P4875298562657142387.a 2 : ℤ) : ℝ) := by
    rw [hdef 2, hR2]
    have eang : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
      push_cast
      ring
    rw [eang, Real.cos_two_pi, Real.sin_two_pi]
    push_cast
    ring
  have hb3 : P1133837841518500189.a 3 =
      ((P4875298562657142387.a 3 : ℤ) : ℝ) := by
    rw [hdef 3, hR3]
    have eang : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        2 * Real.pi / 3 + ((1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [eang, hcos_per 1, hsin_per 1, hcos23, hsin23, hterm_pos]
    push_cast
    ring
  have hblock : ∀ k : ℕ, P1133837841518500189.a k =
        ((P4875298562657142387.a k : ℤ) : ℝ) ∧
      P1133837841518500189.a (k + 1) =
        ((P4875298562657142387.a (k + 1) : ℤ) : ℝ) ∧
      P1133837841518500189.a (k + 2) =
        ((P4875298562657142387.a (k + 2) : ℤ) : ℝ) ∧
      P1133837841518500189.a (k + 3) =
        ((P4875298562657142387.a (k + 3) : ℤ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      exact ⟨hb0, hb1, hb2, hb3⟩
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      refine ⟨ih1, ih2, ih3, ?_⟩
      show P1133837841518500189.a (k + 4) =
        ((P4875298562657142387.a (k + 4) : ℤ) : ℝ)
      rw [hFstep k, ih3, ih1, ih0, hstepR k]
      push_cast
      ring
  obtain ⟨h0, -, -, -⟩ := hblock n
  rw [hA n]
  exact h0
