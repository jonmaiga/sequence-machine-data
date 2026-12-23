import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-12+3*cos(2*(n+1)*π/3)-5*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047289.P18393035914213265688.correct : A047289.P18393035914213265688.Spec := by
  intro n
  have hdef : ∀ m : ℕ, P18393035914213265688.a m =
      (((21 * (m + 1) : ℤ) - 12 : ℝ) + 3 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) -
        5 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro m
    rfl
  have hR : ∀ m : ℕ, A047289 (m + 1) = A047289.P5125561655512386469.a m := fun m => rfl
  have hb_rec : ∀ m : ℕ, A047289.P5125561655512386469.a m =
      SequenceMachineLib.rec [0, 4, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m :=
    fun m => rfl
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
  have hs3 : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hprod_pos : 5 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 15 / 2 := by
    linear_combination (5 / 2 : ℝ) * hs3
  have hprod_neg : 5 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(15 / 2 : ℝ) := by
    linear_combination (-(5 / 2) : ℝ) * hs3
  have hb0 : A047289.P5125561655512386469.a 0 = 0 := by
    rw [hb_rec 0, SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  have hb1 : A047289.P5125561655512386469.a 1 = 4 := by
    rw [hb_rec 1, SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  have hb2 : A047289.P5125561655512386469.a 2 = 6 := by
    rw [hb_rec 2, SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  have hb3 : A047289.P5125561655512386469.a 3 = 7 := by
    rw [hb_rec 3, SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  have hb_step : ∀ m : ℕ, 4 ≤ m →
      A047289.P5125561655512386469.a m =
        A047289.P5125561655512386469.a (m - 1) + A047289.P5125561655512386469.a (m - 3) -
          A047289.P5125561655512386469.a (m - 4) := by
    intro m hm
    have hlen : ([0, 4, 6, 7] : List ℤ).length ≤ m := by
      have hlen4 : ([0, 4, 6, 7] : List ℤ).length = 4 := rfl
      omega
    have hstep := SequenceMachineLib.rec_of_le ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    simp [h1, h3, h4] at hstep
    rw [hb_rec m, hb_rec (m - 1), hb_rec (m - 3), hb_rec (m - 4)]
    exact hstep
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n
      · have eang : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
          push_cast
          ring
        rw [hdef 0, hR 0, hb0, eang, hcos23, hsin23, hprod_pos]
        norm_num
      · have eang : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
          push_cast
          ring
        rw [hdef 1, hR 1, hb1, eang, hcos43, hsin43, hprod_neg]
        norm_num
      · have eang : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
          push_cast
          ring
        rw [hdef 2, hR 2, hb2, eang, Real.cos_two_pi, Real.sin_two_pi]
        norm_num
      · have eang : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [hdef 3, hR 3, hb3, eang, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23,
          hsin23, hprod_pos]
        norm_num
    · have hn4 : 4 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      rw [hR (n - 1)] at ih1
      rw [hR (n - 3)] at ih3
      rw [hR (n - 4)] at ih4
      rw [hR n, hb_step n hn4]
      push_cast
      rw [← ih1, ← ih3, ← ih4, hdef n, hdef (n - 1), hdef (n - 3), hdef (n - 4)]
      push_cast
      have hc1 : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        ring
      have hc3 : (((n - 3 : ℕ) : ℝ)) = (n : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ n)]
        push_cast
        ring
      have hc4 : (((n - 4 : ℕ) : ℝ)) = (n : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega : 4 ≤ n)]
        push_cast
        ring
      rw [hc1, hc3, hc4]
      have hcos3 : Real.cos (2 * ((n : ℝ) - 3 + 1) * Real.pi / 3) =
          Real.cos (2 * ((n : ℝ) + 1) * Real.pi / 3) := by
        have eang : 2 * ((n : ℝ) + 1) * Real.pi / 3 =
            2 * ((n : ℝ) - 3 + 1) * Real.pi / 3 + 2 * Real.pi := by ring
        rw [eang, Real.cos_add_two_pi]
      have hsin3 : Real.sin (2 * ((n : ℝ) - 3 + 1) * Real.pi / 3) =
          Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) := by
        have eang : 2 * ((n : ℝ) + 1) * Real.pi / 3 =
            2 * ((n : ℝ) - 3 + 1) * Real.pi / 3 + 2 * Real.pi := by ring
        rw [eang, Real.sin_add_two_pi]
      have hcos4 : Real.cos (2 * ((n : ℝ) - 4 + 1) * Real.pi / 3) =
          Real.cos (2 * ((n : ℝ) - 1 + 1) * Real.pi / 3) := by
        have eang : 2 * ((n : ℝ) - 1 + 1) * Real.pi / 3 =
            2 * ((n : ℝ) - 4 + 1) * Real.pi / 3 + 2 * Real.pi := by ring
        rw [eang, Real.cos_add_two_pi]
      have hsin4 : Real.sin (2 * ((n : ℝ) - 4 + 1) * Real.pi / 3) =
          Real.sin (2 * ((n : ℝ) - 1 + 1) * Real.pi / 3) := by
        have eang : 2 * ((n : ℝ) - 1 + 1) * Real.pi / 3 =
            2 * ((n : ℝ) - 4 + 1) * Real.pi / 3 + 2 * Real.pi := by ring
        rw [eang, Real.sin_add_two_pi]
      rw [hcos3, hsin3, hcos4, hsin4]
      ring
