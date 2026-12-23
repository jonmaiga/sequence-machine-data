import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-6-3*cos(2*(n+1)*π/3)-5*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047321.P8862457131845828782.correct : A047321.P8862457131845828782.Spec := by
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
  have htpos : 5 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 15 / 2 := by
    calc 5 * Real.sqrt 3 * (Real.sqrt 3 / 2) = (5 / 2) * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 15 / 2 := by rw [hss]; norm_num
  have htneg : 5 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -15 / 2 := by
    calc 5 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -((5 / 2) * (Real.sqrt 3 * Real.sqrt 3)) := by ring
      _ = -15 / 2 := by rw [hss]; norm_num
  have hs0 : A047321.P4063445747886517755.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047321.P4063445747886517755.a] using h
  have hs1 : A047321.P4063445747886517755.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047321.P4063445747886517755.a] using h
  have hs2 : A047321.P4063445747886517755.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047321.P4063445747886517755.a] using h
  have hs3 : A047321.P4063445747886517755.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047321.P4063445747886517755.a] using h
  have hrec_step : ∀ m : ℕ,
      A047321.P4063445747886517755.a (m + 4) =
        A047321.P4063445747886517755.a (m + 3) +
          A047321.P4063445747886517755.a (m + 1) -
          A047321.P4063445747886517755.a m := by
    intro m
    have hlen : ([1, 5, 6, 8] : List ℤ).length ≤ m + 4 := by
      show 4 ≤ m + 4
      omega
    have h := SequenceMachineLib.rec_of_le ([1, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4) hlen
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    have e4 : m + 4 - 4 = m := by omega
    simp only [A047321.P4063445747886517755.a]
    rw [h]
    simp only [e1, e3, e4]
    rw [if_pos (show m + 3 < m + 4 by omega), if_pos (show m + 1 < m + 4 by omega),
      if_pos (show m < m + 4 by omega)]
  have key : ∀ n : ℕ,
      (((21 * (n + 1) : ℤ) - 6 : ℝ) - 3 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) -
        5 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9 =
      ((A047321.P4063445747886517755.a n : ℤ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos23, hsin23, htpos, hs0]
          push_cast
          norm_num
        · have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              4 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos43, hsin43, htneg, hs1]
          push_cast
          norm_num
        · have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi, Real.sin_two_pi, hs2]
          push_cast
          norm_num
        · have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, htpos, hs3]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih0 := ih m (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih3 := ih (m + 3) (by omega)
        have ep4 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep3 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [ep4, Real.cos_add_two_pi, Real.sin_add_two_pi, hrec_step m]
        rw [ep3, Real.cos_add_two_pi, Real.sin_add_two_pi] at ih3
        push_cast at ih0 ih1 ih3 ⊢
        linear_combination ih3 + ih1 - ih0
  simpa [P8862457131845828782.a, A047321] using key n
