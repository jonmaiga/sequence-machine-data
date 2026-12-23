import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-2-cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/3` -/
theorem A047254.P626169624978456188.correct : A047254.P626169624978456188.Spec := by
  intro n
  have hdef : ∀ k : ℕ, P626169624978456188.a k =
      (((6 * (k + 1) : ℤ) - 2 : ℝ) - Real.cos ((2 * (k + 1) : ℝ) * Real.pi / 3) +
        Real.sqrt (3 : ℝ) * Real.sin ((2 * (k + 1) : ℝ) * Real.pi / 3)) / 3 := by
    intro k
    rfl
  have hA : ∀ k : ℕ, A047254 (k + 1) =
      A047254.P975492896153018350.a k := fun k => rfl
  have hb0 : A047254.P975492896153018350.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    exact h
  have hb1 : A047254.P975492896153018350.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    exact h
  have hb2 : A047254.P975492896153018350.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    exact h
  have hb3 : A047254.P975492896153018350.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    exact h
  have hcos2 : Real.cos (2 * Real.pi / 3) = (-(1 / 2) : ℝ) := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos2pi : Real.cos (2 * Real.pi) = 1 := by
    have e : 2 * Real.pi = Real.pi + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi]
    norm_num
  have hsin2pi : Real.sin (2 * Real.pi) = 0 := by
    have e : 2 * Real.pi = Real.pi + Real.pi := by ring
    rw [e, Real.sin_add, Real.cos_pi, Real.sin_pi]
    ring
  have hcos_add_2pi : ∀ x : ℝ, Real.cos (x + 2 * Real.pi) = Real.cos x := by
    intro x
    rw [Real.cos_add, hcos2pi, hsin2pi]
    ring
  have hsin_add_2pi : ∀ x : ℝ, Real.sin (x + 2 * Real.pi) = Real.sin x := by
    intro x
    rw [Real.sin_add, hcos2pi, hsin2pi]
    ring
  have hperCos : ∀ k : ℕ,
      Real.cos ((2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3)) =
        Real.cos ((2 * (((k : ℕ) : ℝ) + 1) * Real.pi / 3)) := by
    intro k
    have e : (2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        (2 * (((k : ℕ) : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
      push_cast
      ring
    rw [e, hcos_add_2pi]
  have hperSin : ∀ k : ℕ,
      Real.sin ((2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3)) =
        Real.sin ((2 * (((k : ℕ) : ℝ) + 1) * Real.pi / 3)) := by
    intro k
    have e : (2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        (2 * (((k : ℕ) : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
      push_cast
      ring
    rw [e, hsin_add_2pi]
  have hcos4 : Real.cos (Real.pi / 3 + Real.pi) = (-(1 / 2) : ℝ) := by
    rw [Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin4 : Real.sin (Real.pi / 3 + Real.pi) = -(Real.sqrt 3 / 2) := by
    rw [Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]
    ring
  have hss : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hterm : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 / 2 := by
    have e : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2 := by ring
    rw [e, hss]
  have htermNeg : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(3 / 2) := by
    have e : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -((Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2) := by ring
    rw [e, hss]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn4 : 4 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn4
      have hrec : A047254.P975492896153018350.a (m + 4) =
          A047254.P975492896153018350.a (m + 3) +
            A047254.P975492896153018350.a (m + 1) -
            A047254.P975492896153018350.a m := by
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [2, 3, 5, 8]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
          (n := m + 4) (Nat.le_add_left 4 m)
        have e1 : m + 4 - 1 = m + 3 := by omega
        have e2 : m + 4 - 3 = m + 1 := by omega
        have e3 : m + 4 - 4 = m := by omega
        have c1 : m + 3 < m + 4 := by omega
        have c2 : m + 1 < m + 4 := by omega
        have c3 : m < m + 4 := by omega
        simp [e1, e2, e3, c1, c2, c3] at h
        exact h
      rw [hdef (m + 4), hA (m + 4), hrec]
      simp only [Int.cast_add, Int.cast_sub]
      rw [← hA (m + 3), ← hA (m + 1), ← hA m,
        ← ih (m + 3) (by omega), ← ih (m + 1) (by omega), ← ih m (by omega),
        hdef (m + 3), hdef (m + 1), hdef m]
      rw [show m + 4 = m + 1 + 3 by omega]
      rw [hperCos (m + 1), hperSin (m + 1), hperCos m, hperSin m]
      push_cast
      ring
    · have hnlt : n < 4 := by omega
      interval_cases n
      · rw [hdef 0, hA 0, hb0]
        have e : (2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3 = 2 * Real.pi / 3 := by
          push_cast
          ring
        rw [e, hcos2, hsin2]
        push_cast
        rw [hterm]
        norm_num
      · rw [hdef 1, hA 1, hb1]
        have e : (2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3 =
            Real.pi / 3 + Real.pi := by
          push_cast
          ring
        rw [e, hcos4, hsin4]
        push_cast
        rw [htermNeg]
        norm_num
      · rw [hdef 2, hA 2, hb2]
        have e : (2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3 = 2 * Real.pi := by
          push_cast
          ring
        rw [e, hcos2pi, hsin2pi]
        push_cast
        norm_num
      · rw [hdef 3, hA 3, hb3]
        have e : (2 * ((3 : ℕ) + 1) : ℝ) * Real.pi / 3 =
            2 * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [e, hcos_add_2pi, hsin_add_2pi, hcos2, hsin2]
        push_cast
        rw [hterm]
        norm_num
