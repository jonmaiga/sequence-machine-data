import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-4+cos(2*(n+1)*π/3)-sqrt(3)*sin(2*π*(n+1)/3))/3` -/
theorem A047271.P17646970161225860415.correct : A047271.P17646970161225860415.Spec := by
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
  have hcos83 : Real.cos (8 * Real.pi / 3) = -1 / 2 := by
    have e : (8 : ℝ) * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by ring
    rw [e, Real.cos_add_two_pi, hcos23]
  have hsin83 : Real.sin (8 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : (8 : ℝ) * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by ring
    rw [e, Real.sin_add_two_pi, hsin23]
  have hss : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have htpos : Real.sqrt (3 : ℝ) * (Real.sqrt 3 / 2) = 3 / 2 := by
    calc Real.sqrt 3 * (Real.sqrt 3 / 2) = (Real.sqrt 3 * Real.sqrt 3) / 2 := by ring
      _ = 3 / 2 := by rw [hss]
  have htneg : Real.sqrt (3 : ℝ) * (-(Real.sqrt 3 / 2)) = -3 / 2 := by
    calc Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -((Real.sqrt 3 * Real.sqrt 3) / 2) := by ring
      _ = -(3 / 2) := by rw [hss]
      _ = -3 / 2 := by norm_num
  have hr0 : A047271.P4758711387469422698.a 0 = (0 : ℤ) := by
    simpa [A047271.P4758711387469422698.a] using
      SequenceMachineLib.rec_of_lt ([0, 3, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
  have hr1 : A047271.P4758711387469422698.a 1 = (3 : ℤ) := by
    simpa [A047271.P4758711387469422698.a] using
      SequenceMachineLib.rec_of_lt ([0, 3, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
  have hr2 : A047271.P4758711387469422698.a 2 = (5 : ℤ) := by
    simpa [A047271.P4758711387469422698.a] using
      SequenceMachineLib.rec_of_lt ([0, 3, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
  have hr3 : A047271.P4758711387469422698.a 3 = (6 : ℤ) := by
    simpa [A047271.P4758711387469422698.a] using
      SequenceMachineLib.rec_of_lt ([0, 3, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
  have hrstep : ∀ m : ℕ, A047271.P4758711387469422698.a (m + 4) =
      A047271.P4758711387469422698.a (m + 3) +
        A047271.P4758711387469422698.a (m + 1) -
        A047271.P4758711387469422698.a m := by
    intro m
    have hlen : ([0, 3, 5, 6] : List ℤ).length ≤ m + 4 := by
      show (4 : ℕ) ≤ m + 4
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 3, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4) hlen
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 3 = m + 1 := by omega
    have e3 : m + 4 - 4 = m := by omega
    have g1 : m + 3 < m + 4 := by omega
    have g2 : m + 1 < m + 4 := by omega
    have g3 : m < m + 4 := by omega
    simpa [A047271.P4758711387469422698.a, e1, e2, e3, g1, g2, g3] using h
  have key : ∀ n : ℕ,
      (((6 * (n + 1) : ℤ) - 4 : ℝ) + Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) -
        Real.sqrt (3 : ℝ) * Real.sin (2 * Real.pi * (n + 1 : ℝ) / 3)) / 3 =
      ((A047271.P4758711387469422698.a n : ℤ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have ec : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
            push_cast
            ring
          have es : 2 * Real.pi * (((0 : ℕ) : ℝ) + 1) / 3 = 2 * Real.pi / 3 := by
            push_cast
            ring
          rw [ec, es, hcos23, hsin23, htpos, hr0]
          push_cast
          norm_num
        · have ec : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
            push_cast
            ring
          have es : 2 * Real.pi * (((1 : ℕ) : ℝ) + 1) / 3 = 4 * Real.pi / 3 := by
            push_cast
            ring
          rw [ec, es, hcos43, hsin43, htneg, hr1]
          push_cast
          norm_num
        · have ec : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
            push_cast
            ring
          have es : 2 * Real.pi * (((2 : ℕ) : ℝ) + 1) / 3 = 2 * Real.pi := by
            push_cast
            ring
          rw [ec, es, Real.cos_two_pi, Real.sin_two_pi, hr2]
          push_cast
          norm_num
        · have ec : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 = 8 * Real.pi / 3 := by
            push_cast
            ring
          have es : 2 * Real.pi * (((3 : ℕ) : ℝ) + 1) / 3 = 8 * Real.pi / 3 := by
            push_cast
            ring
          rw [ec, es, hcos83, hsin83, htpos, hr3]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih3 := ih (m + 3) (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        rw [hrstep m]
        simp only [Int.cast_add, Int.cast_sub]
        rw [← ih3, ← ih1, ← ih0]
        have e1c : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have e1s : 2 * Real.pi * (((m + 4 : ℕ) : ℝ) + 1) / 3 =
            2 * Real.pi * (((m + 1 : ℕ) : ℝ) + 1) / 3 + 2 * Real.pi := by
          push_cast
          ring
        have e3c : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have e3s : 2 * Real.pi * (((m + 3 : ℕ) : ℝ) + 1) / 3 =
            2 * Real.pi * (((m : ℕ) : ℝ) + 1) / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [e1c, Real.cos_add_two_pi, e1s, Real.sin_add_two_pi,
          e3c, Real.cos_add_two_pi, e3s, Real.sin_add_two_pi]
        push_cast
        ring
  simpa [P17646970161225860415.a, A047271] using key n
