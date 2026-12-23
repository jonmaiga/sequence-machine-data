import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-6-12*cos(2*(n+1)*π/3)+4*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047364.P9787588606884177557.correct : A047364.P9787588606884177557.Spec := by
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
    have e : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
    rw [e, hss]
    norm_num
  have hterm_neg : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
    have e : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
    rw [e, hss]
    norm_num
  have hb0 : A047364.P6091633767157942556.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047364.P6091633767157942556.a] using h
  have hb1 : A047364.P6091633767157942556.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047364.P6091633767157942556.a] using h
  have hb2 : A047364.P6091633767157942556.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047364.P6091633767157942556.a] using h
  have hb3 : A047364.P6091633767157942556.a 3 = 10 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047364.P6091633767157942556.a] using h
  have key : ∀ n : ℕ,
      (((21 * (n + 1) : ℤ) - 6 : ℝ) - 12 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) +
        4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9 =
      ((A047364.P6091633767157942556.a n) : ℝ) := by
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
        have ih0 := ih m (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih3 := ih (m + 3) (by omega)
        have hrec_int : A047364.P6091633767157942556.a (m + 4) =
            A047364.P6091633767157942556.a (m + 3) +
            A047364.P6091633767157942556.a (m + 1) -
            A047364.P6091633767157942556.a m := by
          have h := SequenceMachineLib.rec_of_le ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4) (by
            have hlen : ([3, 4, 5, 10] : List ℤ).length = 4 := rfl
            rw [hlen]
            omega)
          have e1 : m + 4 - 1 = m + 3 := by omega
          have e3 : m + 4 - 3 = m + 1 := by omega
          have e4 : m + 4 - 4 = m := by omega
          simpa [A047364.P6091633767157942556.a, e1, e3, e4, show m + 3 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega] using h
        have hrec : ((A047364.P6091633767157942556.a (m + 4)) : ℝ) =
            ((A047364.P6091633767157942556.a (m + 3)) : ℝ) +
            ((A047364.P6091633767157942556.a (m + 1)) : ℝ) -
            ((A047364.P6091633767157942556.a m) : ℝ) := by
          exact_mod_cast hrec_int
        have ep4 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep3 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [ep4, Real.cos_add_two_pi, Real.sin_add_two_pi]
        rw [ep3, Real.cos_add_two_pi, Real.sin_add_two_pi] at ih3
        push_cast at ih0 ih1 ih3 ⊢
        linear_combination ih1 - hrec + ih3 - ih0
  simpa [P9787588606884177557.a, A047364, A047364.P6091633767157942556.a] using key n
