import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-15-3*cos(2*(n+1)*π/3)-5*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047375.P7608311632704066987.correct : A047375.P7608311632704066987.Spec := by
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
  have hterm_pos : 5 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 15 / 2 := by
    calc 5 * Real.sqrt 3 * (Real.sqrt 3 / 2) =
          (5 / 2) * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 15 / 2 := by rw [hss]; norm_num
  have hterm_neg : 5 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -15 / 2 := by
    calc 5 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) =
          -((5 / 2) * (Real.sqrt 3 * Real.sqrt 3)) := by ring
      _ = -15 / 2 := by rw [hss]; norm_num
  have h0 : A047375.P15012479228159849092.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(0 : ℤ), 4, 5, 7])
      (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047375.P15012479228159849092.a] using h
  have h1 : A047375.P15012479228159849092.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(0 : ℤ), 4, 5, 7])
      (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047375.P15012479228159849092.a] using h
  have h2 : A047375.P15012479228159849092.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(0 : ℤ), 4, 5, 7])
      (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047375.P15012479228159849092.a] using h
  have h3 : A047375.P15012479228159849092.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(0 : ℤ), 4, 5, 7])
      (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047375.P15012479228159849092.a] using h
  have hstep : ∀ k, 4 ≤ k →
      A047375.P15012479228159849092.a k =
        A047375.P15012479228159849092.a (k - 1) +
        A047375.P15012479228159849092.a (k - 3) -
        A047375.P15012479228159849092.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le (seeds := [(0 : ℤ), 4, 5, 7])
      (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simp; exact hk)
    have e1 : k - 1 < k := by omega
    have e3 : k - 3 < k := by omega
    have e4 : k - 4 < k := by omega
    simpa [A047375.P15012479228159849092.a, e1, e3, e4] using h
  have key : ∀ k : ℕ,
      (A047375.P15012479228159849092.a k : ℝ) =
      (((21 * (k + 1) : ℤ) - 15 : ℝ) -
        3 * Real.cos ((2 * (k + 1) : ℝ) * Real.pi / 3) -
        5 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (k + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 := by
            push_cast
            ring
          rw [h0, e, hcos23, hsin23, hterm_pos]
          push_cast
          norm_num
        · have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              4 * Real.pi / 3 := by
            push_cast
            ring
          rw [h1, e, hcos43, hsin43, hterm_neg]
          push_cast
          norm_num
        · have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi := by
            push_cast
            ring
          rw [h2, e, Real.cos_two_pi, Real.sin_two_pi]
          push_cast
          norm_num
        · have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [h3, e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hterm_pos]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
        have ih_m := ih m (by omega)
        have ih_m1 := ih (m + 1) (by omega)
        have ih_m3 := ih (m + 3) (by omega)
        have hs4 := hstep (m + 4) (by omega)
        have s1 : m + 4 - 1 = m + 3 := by omega
        have s3 : m + 4 - 3 = m + 1 := by omega
        have s4 : m + 4 - 4 = m := by omega
        rw [s1, s3, s4] at hs4
        have ep1 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep3 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [hs4]
        simp only [Int.cast_add, Int.cast_sub]
        rw [ih_m3, ih_m1, ih_m, ep1, ep3, Real.cos_add_two_pi, Real.sin_add_two_pi,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
        push_cast
        ring
  simpa [P7608311632704066987.a, A047375, A047375.P15012479228159849092.a] using (key n).symm
