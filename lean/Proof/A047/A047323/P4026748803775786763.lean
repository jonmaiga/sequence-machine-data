import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-3-6*cos(2*(n+1)*π/3)-2*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047323.P4026748803775786763.correct : A047323.P4026748803775786763.Spec := by
  intro n
  have hdef : ∀ m : ℕ, P4026748803775786763.a m =
      (21 * (m : ℝ) + 18 - 6 * Real.cos (2 * ((m : ℝ) + 1) * Real.pi / 3) -
        2 * Real.sqrt (3 : ℝ) * Real.sin (2 * ((m : ℝ) + 1) * Real.pi / 3)) / 9 := by
    intro m
    simp only [P4026748803775786763.a, SequenceMachineLib.memo_apply]
    push_cast
    ring_nf
  have hb0 : A047323.P3537083881865610159.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    exact h
  have hb1 : A047323.P3537083881865610159.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    exact h
  have hb2 : A047323.P3537083881865610159.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    exact h
  have hb3 : A047323.P3537083881865610159.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    exact h
  have hrec : ∀ t : ℕ, A047323.P3537083881865610159.a (t + 4) =
      A047323.P3537083881865610159.a (t + 3) +
        A047323.P3537083881865610159.a (t + 1) -
        A047323.P3537083881865610159.a t := by
    intro t
    have h := SequenceMachineLib.rec_of_le ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := t + 4)
      (by have hlen : ([2, 5, 6, 9] : List ℤ).length = 4 := rfl; omega)
    dsimp only at h
    simp only [show t + 4 - 1 = t + 3 by omega, show t + 4 - 3 = t + 1 by omega,
      show t + 4 - 4 = t by omega] at h
    simp [show t + 3 < t + 4 by omega, show t + 1 < t + 4 by omega,
      show t < t + 4 by omega] at h
    exact h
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
  have key : ∀ m : ℕ,
      ((A047323.P3537083881865610159.a m : ℤ) : ℝ) = P4026748803775786763.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [hb0, hdef 0]
          have eang : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
          rw [eang, hcos23, hsin23]
          push_cast
          ring_nf <;> norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ (3 : ℝ) by norm_num)]
        · rw [hb1, hdef 1]
          have eang : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
          rw [eang, hcos43, hsin43]
          push_cast
          ring_nf <;> norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ (3 : ℝ) by norm_num)]
        · rw [hb2, hdef 2]
          have eang : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
          rw [eang, Real.cos_two_pi, Real.sin_two_pi]
          push_cast
          ring_nf <;> norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ (3 : ℝ) by norm_num)]
        · rw [hb3, hdef 3]
          have eang : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by ring
          rw [eang, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23]
          push_cast
          ring_nf <;> norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ (3 : ℝ) by norm_num)]
      · obtain ⟨t, rfl⟩ : ∃ t, m = t + 4 := ⟨m - 4, by omega⟩
        have ih3 := ih (t + 3) (by omega)
        have ih1 := ih (t + 1) (by omega)
        have ih0 := ih t (by omega)
        rw [hrec t]
        push_cast
        rw [ih3, ih1, ih0, hdef (t + 3), hdef (t + 1), hdef t, hdef (t + 4)]
        have hc4 : Real.cos (2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.cos (2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              (2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi]
        have hc3 : Real.cos (2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.cos (2 * (((t : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              (2 * (((t : ℕ) : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi]
        have hs4 : Real.sin (2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              (2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.sin_add_two_pi]
        have hs3 : Real.sin (2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((t : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              (2 * (((t : ℕ) : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.sin_add_two_pi]
        rw [hc4, hc3, hs4, hs3]
        push_cast
        ring
  have hA : (A047323 (n + 1) : ℝ) =
      ((A047323.P3537083881865610159.a n : ℤ) : ℝ) := rfl
  rw [hA]
  exact (key n).symm
