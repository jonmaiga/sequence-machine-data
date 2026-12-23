import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*(n+1)/3-2+4*sin(2*(n+1)*π/3)/(3*sqrt(3))` -/
theorem A047387.P1203563132476946152.correct : A047387.P1203563132476946152.Spec := by
  intro n
  have hsin_period : ∀ (x : ℝ) (k : ℕ),
      Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [show x + ((k : ℝ) + 1) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, ih]
  have hsin_add : ∀ x : ℝ, Real.sin (x + 2 * Real.pi) = Real.sin x := by
    intro x
    have h := hsin_period x 1
    simpa using h
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : (4 : ℝ) * Real.pi / 3 = -(2 * Real.pi / 3) + 2 * Real.pi := by ring
    rw [e, hsin_add, Real.sin_neg, hsin23]
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3_pos
  have hden_ne : (3 : ℝ) * Real.sqrt 3 ≠ 0 :=
    mul_ne_zero (by norm_num) hsqrt3_ne
  have hterm_pos : 4 * (Real.sqrt 3 / 2) / (3 * Real.sqrt 3) = 2 / 3 := by
    field_simp [hsqrt3_ne, hden_ne]; ring
  have hterm_neg : 4 * (-(Real.sqrt 3 / 2)) / (3 * Real.sqrt 3) = -(2 / 3) := by
    field_simp [hsqrt3_ne, hden_ne]; ring
  have hb0 : P11567559832869142688.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P11567559832869142688.a] using h
  have hb1 : P11567559832869142688.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P11567559832869142688.a] using h
  have hb2 : P11567559832869142688.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P11567559832869142688.a] using h
  have hb3 : P11567559832869142688.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P11567559832869142688.a] using h
  have hf0 : 7 * (((0 : ℕ) : ℝ) + 1) / 3 - 2 +
      4 * Real.sin (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) /
        (3 * Real.sqrt 3) = 1 := by
    have e_arg : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
      push_cast
      ring
    rw [e_arg, hsin23, hterm_pos]
    push_cast
    norm_num
  have hf1 : 7 * (((1 : ℕ) : ℝ) + 1) / 3 - 2 +
      4 * Real.sin (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) /
        (3 * Real.sqrt 3) = 2 := by
    have e_arg : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
      push_cast
      ring
    rw [e_arg, hsin43, hterm_neg]
    push_cast
    norm_num
  have hf2 : 7 * (((2 : ℕ) : ℝ) + 1) / 3 - 2 +
      4 * Real.sin (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) /
        (3 * Real.sqrt 3) = 5 := by
    have e_arg : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 0 + 2 * Real.pi := by
      push_cast
      ring
    rw [e_arg, hsin_add, Real.sin_zero]
    push_cast
    norm_num
  have hf3 : 7 * (((3 : ℕ) : ℝ) + 1) / 3 - 2 +
      4 * Real.sin (2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3) /
        (3 * Real.sqrt 3) = 8 := by
    have e_arg : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        2 * Real.pi / 3 + 2 * Real.pi := by
      push_cast
      ring
    rw [e_arg, hsin_add, hsin23, hterm_pos]
    push_cast
    norm_num
  have hBrec : ∀ n, 4 ≤ n → P11567559832869142688.a n =
      P11567559832869142688.a (n - 1) + P11567559832869142688.a (n - 3) -
        P11567559832869142688.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simp only [P11567559832869142688.a]
    rw [h]
    dsimp only []
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
      if_pos (show n - 4 < n by omega)]
  have key : ∀ n, (P11567559832869142688.a n : ℝ) =
      7 * ((n : ℝ) + 1) / 3 - 2 +
        4 * Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) / (3 * Real.sqrt 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hb0]
          exact_mod_cast hf0.symm
        · rw [hb1]
          exact_mod_cast hf1.symm
        · rw [hb2]
          exact_mod_cast hf2.symm
        · rw [hb3]
          exact_mod_cast hf3.symm
      · push_neg at hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have hrec := hBrec (m + 4) (by omega)
        have e1 : m + 4 - 1 = m + 3 := by omega
        have e2 : m + 4 - 3 = m + 1 := by omega
        have e3 : m + 4 - 4 = m := by omega
        rw [e1, e2, e3] at hrec
        have ih3 := ih (m + 3) (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        have hsin1 : Real.sin (2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, hsin_add]
        have hsin2 : Real.sin (2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, hsin_add]
        have hrecR : (P11567559832869142688.a (m + 4) : ℝ) =
            (P11567559832869142688.a (m + 3) : ℝ) +
              (P11567559832869142688.a (m + 1) : ℝ) -
                (P11567559832869142688.a m : ℝ) := by
          exact_mod_cast hrec
        rw [hrecR, ih3, ih1, ih0, hsin1, hsin2]
        push_cast
        ring
  have hn := key n
  simp only [P1203563132476946152.a, A047387, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  push_cast
  exact hn.symm
