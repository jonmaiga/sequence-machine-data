import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-2-cos(2*(n+1)*π/3)-sqrt(3)*sin(2*(n+1)*π/3))/3` -/
theorem A047259.P15459865097047601513.correct : A047259.P15459865097047601513.Spec := by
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
  have hterm_neg : Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -3 / 2 := by
    calc Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -((Real.sqrt 3 * Real.sqrt 3) / 2) := by ring
      _ = -3 / 2 := by rw [hss]; norm_num
  have hb0 : A047259.P9768234234403488961.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (n := 0) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb1 : A047259.P9768234234403488961.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (n := 1) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb2 : A047259.P9768234234403488961.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (n := 2) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb_step : ∀ m : ℕ, A047259.P9768234234403488961.a (m + 3) =
      A047259.P9768234234403488961.a m + 6 := by
    intro m
    have hlen : ([1, 4, 5] : List ℕ).length ≤ m + 3 := by
      have hl : ([1, 4, 5] : List ℕ).length = 3 := rfl
      rw [hl]
      omega
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) hlen
    have hm : m + 3 - 3 = m := by omega
    have hlt : m < m + 3 := by omega
    simpa [A047259.P9768234234403488961.a, hm, hlt] using h
  have key : ∀ n : ℕ,
      (((6 * (n + 1) : ℤ) - 2 : ℝ) - Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) -
        Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 3 =
      (A047259.P9768234234403488961.a n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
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
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have ih0 := ih m (by omega)
        have ep : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [ep, Real.cos_add_two_pi, Real.sin_add_two_pi, hb_step m]
        push_cast at ih0 ⊢
        linear_combination ih0
  simpa [P15459865097047601513.a, A047259] using key n
