import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(15*(n+1)-3-6*cos(2*(n+1)*π/3)+2*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047202.P6363123332083711997.correct : A047202.P6363123332083711997.Spec := by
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
  have hss : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have htpos : 2 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 := by
    have e : 2 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) := by ring
    rw [e, hss]
  have htneg : 2 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -3 := by
    have e : 2 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -(Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) := by ring
    rw [e, hss]
  have hdef : ∀ m : ℕ, P6363123332083711997.a m =
      (((15 * (m + 1) : ℤ) - 3 : ℝ) - 6 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) +
        2 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro m
    rfl
  have hb0 : A047202.P12705462691346672858.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047202.P12705462691346672858.a] using h
  have hb1 : A047202.P12705462691346672858.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047202.P12705462691346672858.a] using h
  have hb2 : A047202.P12705462691346672858.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047202.P12705462691346672858.a] using h
  have hb3 : A047202.P12705462691346672858.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047202.P12705462691346672858.a] using h
  have hrec : ∀ m : ℕ, A047202.P12705462691346672858.a (m + 4) =
      A047202.P12705462691346672858.a (m + 3) + A047202.P12705462691346672858.a (m + 1) -
        A047202.P12705462691346672858.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4)
      (by exact Nat.le_add_left 4 m)
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    have e4 : m + 4 - 4 = m := by omega
    simp only [A047202.P12705462691346672858.a]
    simp only [e1, e3, e4, if_pos (show m + 3 < m + 4 by omega),
      if_pos (show m + 1 < m + 4 by omega), if_pos (show m < m + 4 by omega)] at h
    exact h
  have key : ∀ n : ℕ, (A047202.P12705462691346672858.a n : ℝ) =
      P6363123332083711997.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hb0, hdef 0]
          have eang : ((2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3) = 2 * Real.pi / 3 := by
            push_cast
            ring
          rw [eang, hcos23, hsin23, htpos]
          push_cast
          ring
        · rw [hb1, hdef 1]
          have eang : ((2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3) = 4 * Real.pi / 3 := by
            push_cast
            ring
          rw [eang, hcos43, hsin43, htneg]
          push_cast
          ring
        · rw [hb2, hdef 2]
          have eang : ((2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3) = 2 * Real.pi := by
            push_cast
            ring
          rw [eang, Real.cos_two_pi, Real.sin_two_pi]
          push_cast
          ring
        · rw [hb3, hdef 3]
          have eang : ((2 * ((3 : ℕ) + 1) : ℝ) * Real.pi / 3) =
              2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [eang, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, htpos]
          push_cast
          ring
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
        have hc1 : Real.cos ((2 * (m + 4 + 1) : ℝ) * Real.pi / 3) =
            Real.cos ((2 * (m + 1 + 1) : ℝ) * Real.pi / 3) := by
          have e : ((2 * (m + 4 + 1) : ℝ) * Real.pi / 3) =
              ((2 * (m + 1 + 1) : ℝ) * Real.pi / 3) + ((1 : ℕ) : ℝ) * (2 * Real.pi) := by
            push_cast
            ring
          rw [e, hcos_per 1]
        have hs1 : Real.sin ((2 * (m + 4 + 1) : ℝ) * Real.pi / 3) =
            Real.sin ((2 * (m + 1 + 1) : ℝ) * Real.pi / 3) := by
          have e : ((2 * (m + 4 + 1) : ℝ) * Real.pi / 3) =
              ((2 * (m + 1 + 1) : ℝ) * Real.pi / 3) + ((1 : ℕ) : ℝ) * (2 * Real.pi) := by
            push_cast
            ring
          rw [e, hsin_per 1]
        have hc2 : Real.cos ((2 * (m + 3 + 1) : ℝ) * Real.pi / 3) =
            Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) := by
          have e : ((2 * (m + 3 + 1) : ℝ) * Real.pi / 3) =
              ((2 * (m + 1) : ℝ) * Real.pi / 3) + ((1 : ℕ) : ℝ) * (2 * Real.pi) := by
            push_cast
            ring
          rw [e, hcos_per 1]
        have hs2 : Real.sin ((2 * (m + 3 + 1) : ℝ) * Real.pi / 3) =
            Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3) := by
          have e : ((2 * (m + 3 + 1) : ℝ) * Real.pi / 3) =
              ((2 * (m + 1) : ℝ) * Real.pi / 3) + ((1 : ℕ) : ℝ) * (2 * Real.pi) := by
            push_cast
            ring
          rw [e, hsin_per 1]
        rw [hrec m]
        push_cast
        rw [ih (m + 3) (by omega), ih (m + 1) (by omega), ih m (by omega)]
        rw [hdef (m + 3), hdef (m + 1), hdef m, hdef (m + 4)]
        push_cast
        rw [hc1, hs1, hc2, hs2]
        push_cast
        ring
  intro n
  have hA : A047202 (n + 1) = A047202.P12705462691346672858.a n := by
    simp [A047202]
  rw [hA, key n]
