import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(15*(n+1)-9-4*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047205.P17912077321427864994.correct : A047205.P17912077321427864994.Spec := by
  intro n
  have hdef : ∀ k : ℕ, P17912077321427864994.a k =
      (((15 * (k + 1) : ℤ) - 9 : ℝ) - 4 * Real.sqrt (3 : ℝ) *
        Real.sin ((2 * (k + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro k
    rfl
  have hA : ∀ n : ℕ, A047205 (n + 1) =
      A047205.P15681585372041631801.a n := by
    intro n
    rfl
  have hB0 : A047205.P15681585372041631801.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 5]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    exact h
  have hB1 : A047205.P15681585372041631801.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 5]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    exact h
  have hB2 : A047205.P15681585372041631801.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 5]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    exact h
  have hB3 : A047205.P15681585372041631801.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 5]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    exact h
  have hBrec : ∀ n : ℕ, 4 ≤ n →
      A047205.P15681585372041631801.a n =
        A047205.P15681585372041631801.a (n - 1) +
        A047205.P15681585372041631801.a (n - 3) -
        A047205.P15681585372041631801.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 3, 4, 5]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    dsimp only at h
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)] at h
    exact h
  have hsin_per : ∀ (k : ℕ) (x : ℝ), Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have e : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [e, Real.sin_add, Real.cos_two_pi, Real.sin_two_pi, ih x]
      ring
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hs_pos_prod : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
    calc (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) =
        2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 6 := by rw [hsq]; norm_num
  have hs_neg_prod : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
    calc (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) =
        -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
      _ = -6 := by rw [hsq]; norm_num
  have key : ∀ n : ℕ, P17912077321427864994.a n =
      (A047205 (n + 1) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [hdef 0, hA 0, hB0]
          push_cast
          have e0 : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
          rw [e0, hsin23, hs_pos_prod]
          norm_num
        · rw [hdef 1, hA 1, hB1]
          push_cast
          have e1 : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
          rw [e1, hsin43, hs_neg_prod]
          norm_num
        · rw [hdef 2, hA 2, hB2]
          push_cast
          have e2 : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
          rw [e2, Real.sin_two_pi]
          norm_num
        · rw [hdef 3, hA 3, hB3]
          push_cast
          have e3 : 2 * ((3 : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + ((1 : ℕ) : ℝ) * (2 * Real.pi) := by
            push_cast
            ring
          rw [e3, hsin_per 1 (2 * Real.pi / 3), hsin23, hs_pos_prod]
          norm_num
      · have hn : 4 ≤ n := by omega
        have i1 : (A047205.P15681585372041631801.a (n - 1) : ℝ) =
            P17912077321427864994.a (n - 1) := by
          rw [← hA (n - 1)]
          exact (ih (n - 1) (by omega)).symm
        have i3 : (A047205.P15681585372041631801.a (n - 3) : ℝ) =
            P17912077321427864994.a (n - 3) := by
          rw [← hA (n - 3)]
          exact (ih (n - 3) (by omega)).symm
        have i4 : (A047205.P15681585372041631801.a (n - 4) : ℝ) =
            P17912077321427864994.a (n - 4) := by
          rw [← hA (n - 4)]
          exact (ih (n - 4) (by omega)).symm
        have c1 : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
          have h1 : (1 : ℕ) ≤ n := by omega
          rw [Nat.cast_sub h1]
          simp
        have c3 : (((n - 3 : ℕ) : ℝ)) = (n : ℝ) - 3 := by
          have h3 : (3 : ℕ) ≤ n := by omega
          rw [Nat.cast_sub h3]
          simp
        have c4 : (((n - 4 : ℕ) : ℝ)) = (n : ℝ) - 4 := by
          have h4 : (4 : ℕ) ≤ n := by omega
          rw [Nat.cast_sub h4]
          simp
        rw [hdef n, hA n, hBrec n hn]
        push_cast
        rw [i1, i3, i4, hdef (n - 1), hdef (n - 3), hdef (n - 4)]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
          Int.cast_one, Int.cast_ofNat]
        rw [c1, c3, c4]
        have esin3 : Real.sin (2 * (((n : ℝ) - 3) + 1) * Real.pi / 3) =
            Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((n : ℝ) - 3) + 1) * Real.pi / 3 +
                ((1 : ℕ) : ℝ) * (2 * Real.pi) =
              2 * ((n : ℝ) + 1) * Real.pi / 3 := by
            push_cast
            ring
          rw [← e, hsin_per 1]
        have esin4 : Real.sin (2 * (((n : ℝ) - 4) + 1) * Real.pi / 3) =
            Real.sin (2 * (((n : ℝ) - 1) + 1) * Real.pi / 3) := by
          have e : 2 * (((n : ℝ) - 4) + 1) * Real.pi / 3 +
                ((1 : ℕ) : ℝ) * (2 * Real.pi) =
              2 * (((n : ℝ) - 1) + 1) * Real.pi / 3 := by
            push_cast
            ring
          rw [← e, hsin_per 1]
        rw [esin3, esin4]
        ring
  exact key n
