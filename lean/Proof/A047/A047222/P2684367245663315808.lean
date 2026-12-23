import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(15*(n+1)-15-3*cos(2*(n+1)*π/3)-sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047222.P2684367245663315808.correct : A047222.P2684367245663315808.Spec := by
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
  have hterm_pos : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 / 2 := by
    rw [show Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
      (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2 by ring, hss]
  have hterm_neg : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -3 / 2 := by
    rw [show Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
      -((Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2) by ring, hss]
    norm_num
  have hb0 : A047222.P6769316524413247814.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([0, 2, 3, 5] : List ℤ).length by decide)
    simpa [A047222.P6769316524413247814.a] using h
  have hb1 : A047222.P6769316524413247814.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([0, 2, 3, 5] : List ℤ).length by decide)
    simpa [A047222.P6769316524413247814.a] using h
  have hb2 : A047222.P6769316524413247814.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([0, 2, 3, 5] : List ℤ).length by decide)
    simpa [A047222.P6769316524413247814.a] using h
  have hb3 : A047222.P6769316524413247814.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([0, 2, 3, 5] : List ℤ).length by decide)
    simpa [A047222.P6769316524413247814.a] using h
  have hrec4 : ∀ m : ℕ, A047222.P6769316524413247814.a (m + 4) =
      A047222.P6769316524413247814.a (m + 3) +
      A047222.P6769316524413247814.a (m + 1) -
      A047222.P6769316524413247814.a m := by
    intro m
    have hlen : ([0, 2, 3, 5] : List ℤ).length ≤ m + 4 := by
      show 4 ≤ m + 4
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    simpa [A047222.P6769316524413247814.a,
      show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega,
      show m + 1 < m + 4 by omega, show m < m + 4 by omega] using h
  have key : ∀ n : ℕ,
      (((15 * (n + 1) : ℤ) - 15 : ℝ) - 3 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) -
        Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9 =
      ((A047222.P6769316524413247814.a n : ℤ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos23, hsin23, hterm_pos, hb0]
          push_cast
          norm_num
        · have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              4 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos43, hsin43, hterm_neg, hb1]
          push_cast
          norm_num
        · have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi, Real.sin_two_pi, hb2]
          push_cast
          norm_num
        · have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hterm_pos, hb3]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih3 := ih (m + 3) (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        have ep4 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep3 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [ep3, Real.cos_add_two_pi, Real.sin_add_two_pi] at ih3
        rw [ep4, Real.cos_add_two_pi, Real.sin_add_two_pi, hrec4 m]
        push_cast at ih3 ih1 ih0 ⊢
        linear_combination ih3 + ih1 - ih0
  simpa [P2684367245663315808.a, A047222] using key n
