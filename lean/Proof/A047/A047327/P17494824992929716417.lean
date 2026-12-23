import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-9*cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047327.P17494824992929716417.correct : A047327.P17494824992929716417.Spec := by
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
    calc Real.sqrt 3 * (Real.sqrt 3 / 2) = (Real.sqrt 3 * Real.sqrt 3) / 2 := by ring
      _ = 3 / 2 := by rw [hss]
  have hterm_neg : Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(3 / 2) := by
    calc Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(Real.sqrt 3 * Real.sqrt 3 / 2) := by ring
      _ = -(3 / 2) := by rw [hss]
  have hf3 : ∀ m : ℕ, P17494824992929716417.a (m + 3) =
      P17494824992929716417.a m + 7 := by
    intro m
    simp only [P17494824992929716417.a, SequenceMachineLib.memo_apply]
    have ep : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
      push_cast
      ring
    rw [ep, Real.cos_add_two_pi, Real.sin_add_two_pi]
    push_cast
    ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A047327, Nat.add_sub_cancel]
    by_cases hn : n < 4
    · interval_cases n
      · have hb0 : A047327.P5576792846900131779.a 0 = 3 := by
          have h := SequenceMachineLib.rec_of_lt ([3, 5, 6, 10] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
          simpa [A047327.P5576792846900131779.a] using h
        rw [hb0]
        simp only [P17494824992929716417.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
          push_cast
          ring
        rw [e, hcos23, hsin23, hterm_pos]
        push_cast
        norm_num
      · have hb1 : A047327.P5576792846900131779.a 1 = 5 := by
          have h := SequenceMachineLib.rec_of_lt ([3, 5, 6, 10] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
          simpa [A047327.P5576792846900131779.a] using h
        rw [hb1]
        simp only [P17494824992929716417.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
          push_cast
          ring
        rw [e, hcos43, hsin43, hterm_neg]
        push_cast
        norm_num
      · have hb2 : A047327.P5576792846900131779.a 2 = 6 := by
          have h := SequenceMachineLib.rec_of_lt ([3, 5, 6, 10] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
          simpa [A047327.P5576792846900131779.a] using h
        rw [hb2]
        simp only [P17494824992929716417.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
          push_cast
          ring
        rw [e, Real.cos_two_pi, Real.sin_two_pi]
        push_cast
        norm_num
      · have hb3 : A047327.P5576792846900131779.a 3 = 10 := by
          have h := SequenceMachineLib.rec_of_lt ([3, 5, 6, 10] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
          simpa [A047327.P5576792846900131779.a] using h
        rw [hb3]
        simp only [P17494824992929716417.a, SequenceMachineLib.memo_apply]
        have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hterm_pos]
        push_cast
        norm_num
    · have hn1 : n - 1 < n := by omega
      have hn3 : n - 3 < n := by omega
      have hn4 : n - 4 < n := by omega
      have hrec : A047327.P5576792846900131779.a n =
          A047327.P5576792846900131779.a (n - 1) +
          A047327.P5576792846900131779.a (n - 3) -
          A047327.P5576792846900131779.a (n - 4) := by
        have h := SequenceMachineLib.rec_of_le ([3, 5, 6, 10] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n)
          (by have hlen : ([3, 5, 6, 10] : List ℤ).length = 4 := rfl; omega)
        simpa [A047327.P5576792846900131779.a, hn1, hn3, hn4] using h
      have ih1 := ih (n - 1) hn1
      have ih3' := ih (n - 3) hn3
      have ih4 := ih (n - 4) hn4
      simp only [A047327, Nat.add_sub_cancel] at ih1 ih3' ih4
      rw [hrec]
      push_cast
      rw [← ih1, ← ih3', ← ih4]
      have hfn : P17494824992929716417.a n =
          P17494824992929716417.a (n - 3) + 7 := by
        have h := hf3 (n - 3)
        rw [show n - 3 + 3 = n by omega] at h
        exact h
      have hfn1 : P17494824992929716417.a (n - 1) =
          P17494824992929716417.a (n - 4) + 7 := by
        have h := hf3 (n - 4)
        rw [show n - 4 + 3 = n - 1 by omega] at h
        exact h
      linarith
