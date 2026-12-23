import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-18-9*cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047343.P12792961661007040816.correct : A047343.P12792961661007040816.Spec := by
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
    calc Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -((Real.sqrt 3 * Real.sqrt 3) / 2) := by ring
      _ = -(3 / 2) := by rw [hss]
  have key : ∀ n : ℕ,
      (((21 * (n + 1) : ℤ) - 18 : ℝ) - 9 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) +
        Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9 =
      ((A047343.P17643466756452464864.a n : ℤ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have hs0 : A047343.P17643466756452464864.a 0 = 1 := by
            have h : SequenceMachineLib.rec ([1, 3, 4, 8] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 =
                ([1, 3, 4, 8] : List ℤ)[0] :=
              SequenceMachineLib.rec_of_lt _ _ (by decide)
            simpa [A047343.P17643466756452464864.a] using h
          have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos23, hsin23, hterm_pos, hs0]
          push_cast
          norm_num
        · have hs1 : A047343.P17643466756452464864.a 1 = 3 := by
            have h : SequenceMachineLib.rec ([1, 3, 4, 8] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 =
                ([1, 3, 4, 8] : List ℤ)[1] :=
              SequenceMachineLib.rec_of_lt _ _ (by decide)
            simpa [A047343.P17643466756452464864.a] using h
          have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              4 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos43, hsin43, hterm_neg, hs1]
          push_cast
          norm_num
        · have hs2 : A047343.P17643466756452464864.a 2 = 4 := by
            have h : SequenceMachineLib.rec ([1, 3, 4, 8] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 =
                ([1, 3, 4, 8] : List ℤ)[2] :=
              SequenceMachineLib.rec_of_lt _ _ (by decide)
            simpa [A047343.P17643466756452464864.a] using h
          have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi, Real.sin_two_pi, hs2]
          push_cast
          norm_num
        · have hs3 : A047343.P17643466756452464864.a 3 = 8 := by
            have h : SequenceMachineLib.rec ([1, 3, 4, 8] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 =
                ([1, 3, 4, 8] : List ℤ)[3] :=
              SequenceMachineLib.rec_of_lt _ _ (by decide)
            simpa [A047343.P17643466756452464864.a] using h
          have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hterm_pos, hs3]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih0 := ih m (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih3 := ih (m + 3) (by omega)
        have hrec : A047343.P17643466756452464864.a (m + 4) =
            A047343.P17643466756452464864.a (m + 3) +
            A047343.P17643466756452464864.a (m + 1) -
            A047343.P17643466756452464864.a m := by
          have h : SequenceMachineLib.rec ([1, 3, 4, 8] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 4) =
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 4)
                (fun i => if i < m + 4 then
                  SequenceMachineLib.rec ([1, 3, 4, 8] : List ℤ)
                    (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) i else 0) :=
            SequenceMachineLib.rec_of_le _ _ (by
              rw [show ([1, 3, 4, 8] : List ℤ).length = 4 from rfl]
              omega)
          have e1 : m + 4 - 1 = m + 3 := by omega
          have e2 : m + 4 - 3 = m + 1 := by omega
          have e3 : m + 4 - 4 = m := by omega
          have l1 : m + 3 < m + 4 := by omega
          have l2 : m + 1 < m + 4 := by omega
          have l3 : m < m + 4 := by omega
          simpa [A047343.P17643466756452464864.a, e1, e2, e3, l1, l2, l3] using h
        have ep1 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep3 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [hrec, ep1, Real.cos_add_two_pi, Real.sin_add_two_pi]
        rw [ep3, Real.cos_add_two_pi, Real.sin_add_two_pi] at ih3
        push_cast at ih0 ih1 ih3 ⊢
        linear_combination ih3 + ih1 - ih0
  simpa [P12792961661007040816.a, A047343] using key n
