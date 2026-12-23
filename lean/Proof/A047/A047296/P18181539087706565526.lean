import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-3-6*cos(2*(n+1)*π/3)+4*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047296.P18181539087706565526.correct : A047296.P18181539087706565526.Spec := by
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
  have hterm_pos : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
    linear_combination 2 * hss
  have hterm_neg : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
    linear_combination -2 * hss
  have hA : ∀ k : ℕ, A047296 (k + 1) = A047296.P14236419836244817206.a k := by
    intro k
    simp [A047296]
  have hr0 : A047296.P14236419836244817206.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([3, 4, 6, 10] : List ℤ).length by decide)
    simpa [A047296.P14236419836244817206.a] using h
  have hr1 : A047296.P14236419836244817206.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([3, 4, 6, 10] : List ℤ).length by decide)
    simpa [A047296.P14236419836244817206.a] using h
  have hr2 : A047296.P14236419836244817206.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([3, 4, 6, 10] : List ℤ).length by decide)
    simpa [A047296.P14236419836244817206.a] using h
  have hr3 : A047296.P14236419836244817206.a 3 = 10 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([3, 4, 6, 10] : List ℤ).length by decide)
    simpa [A047296.P14236419836244817206.a] using h
  have hrec : ∀ m : ℕ, A047296.P14236419836244817206.a (m + 4) =
      A047296.P14236419836244817206.a (m + 3) +
      A047296.P14236419836244817206.a (m + 1) -
      A047296.P14236419836244817206.a m := by
    intro m
    have hlen : ([3, 4, 6, 10] : List ℤ).length ≤ m + 4 := by
      show 4 ≤ m + 4
      omega
    have h := SequenceMachineLib.rec_of_le ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    have e4 : m + 4 - 4 = m := by omega
    simp only [e1, e3, e4,
      if_pos (show m + 3 < m + 4 by omega),
      if_pos (show m + 1 < m + 4 by omega),
      if_pos (show m < m + 4 by omega)] at h
    simpa [A047296.P14236419836244817206.a] using h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n
      · show P18181539087706565526.a 0 =
          ((A047296.P14236419836244817206.a 0 : ℤ) : ℝ)
        rw [hr0]
        simp only [P18181539087706565526.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * Real.pi / 3 := by
          push_cast
          ring
        rw [e, hcos23, hsin23, hterm_pos]
        push_cast
        norm_num
      · show P18181539087706565526.a 1 =
          ((A047296.P14236419836244817206.a 1 : ℤ) : ℝ)
        rw [hr1]
        simp only [P18181539087706565526.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            4 * Real.pi / 3 := by
          push_cast
          ring
        rw [e, hcos43, hsin43, hterm_neg]
        push_cast
        norm_num
      · show P18181539087706565526.a 2 =
          ((A047296.P14236419836244817206.a 2 : ℤ) : ℝ)
        rw [hr2]
        simp only [P18181539087706565526.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * Real.pi := by
          push_cast
          ring
        rw [e, Real.cos_two_pi, Real.sin_two_pi]
        push_cast
        norm_num
      · show P18181539087706565526.a 3 =
          ((A047296.P14236419836244817206.a 3 : ℤ) : ℝ)
        rw [hr3]
        simp only [P18181539087706565526.a, SequenceMachineLib.memo_apply]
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
      simp only [P18181539087706565526.a, SequenceMachineLib.memo_apply, hA] at ih0 ih1 ih3
      show P18181539087706565526.a (m + 4) =
        ((A047296.P14236419836244817206.a (m + 4) : ℤ) : ℝ)
      simp only [P18181539087706565526.a, SequenceMachineLib.memo_apply]
      rw [hrec m]
      have ep1 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
        push_cast
        ring
      have ep0 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
        push_cast
        ring
      rw [ep1, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [ep0, Real.cos_add_two_pi, Real.sin_add_two_pi] at ih3
      push_cast at ih0 ih1 ih3 ⊢
      linear_combination ih3 + ih1 - ih0
