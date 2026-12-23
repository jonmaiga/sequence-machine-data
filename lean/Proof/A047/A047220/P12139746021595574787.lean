import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5*(n+1)/3-2+2*sin(2*(n+1)*π/3)/(3*sqrt(3))` -/
theorem A047220.P12139746021595574787.correct : A047220.P12139746021595574787.Spec := by
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : (4 : ℝ) * Real.pi / 3 = (-(2 * Real.pi / 3) + 2 * Real.pi) := by ring
    rw [e, Real.sin_add_two_pi, Real.sin_neg, hsin23]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 :=
    Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := hsqrt_pos.ne'
  have hterm_pos : 2 * (Real.sqrt 3 / 2) / (3 * Real.sqrt 3) = 1 / 3 := by
    field_simp [hsqrt_ne]
  have hterm_neg : 2 * (-(Real.sqrt 3 / 2)) / (3 * Real.sqrt 3) = -(1 / 3 : ℝ) := by
    field_simp [hsqrt_ne]
  have hb0 : A047220.P4379332822883347461.a 0 = 0 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by decide)
  have hb1 : A047220.P4379332822883347461.a 1 = 1 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by decide)
  have hb2 : A047220.P4379332822883347461.a 2 = 3 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by decide)
  have hb3 : A047220.P4379332822883347461.a 3 = 5 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by decide)
  have key : ∀ n, (A047220.P4379332822883347461.a n : ℝ) = P12139746021595574787.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [hb0]
        simp only [P12139746021595574787.a, SequenceMachineLib.memo_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_ofNat]
        rw [show (2 * ((0 : ℝ) + 1)) * Real.pi / 3 = 2 * Real.pi / 3 by ring, hsin23, hterm_pos]
        push_cast
        norm_num
      · rw [hb1]
        simp only [P12139746021595574787.a, SequenceMachineLib.memo_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_ofNat]
        rw [show (2 * ((1 : ℝ) + 1)) * Real.pi / 3 = 4 * Real.pi / 3 by ring, hsin43, hterm_neg]
        push_cast
        norm_num
      · rw [hb2]
        simp only [P12139746021595574787.a, SequenceMachineLib.memo_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_ofNat]
        rw [show (2 * ((2 : ℝ) + 1)) * Real.pi / 3 = 2 * Real.pi by ring, Real.sin_two_pi]
        push_cast
        norm_num
      · rw [hb3]
        simp only [P12139746021595574787.a, SequenceMachineLib.memo_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_ofNat]
        rw [show (2 * ((3 : ℝ) + 1)) * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi by ring, Real.sin_add_two_pi, hsin23, hterm_pos]
        push_cast
        norm_num
    · have hn4 : 4 ≤ n := by omega
      have hb_rec : A047220.P4379332822883347461.a n = A047220.P4379332822883347461.a (n - 1) + A047220.P4379332822883347461.a (n - 3) - A047220.P4379332822883347461.a (n - 4) := by
        have h1 : n - 1 < n := by omega
        have h3 : n - 3 < n := by omega
        have h4 : n - 4 < n := by omega
        have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show ([0, 1, 3, 5] : List ℤ).length ≤ n by simpa using hn4)
        simp only [if_pos h1, if_pos h3, if_pos h4] at h
        exact h
      have hf_rec : P12139746021595574787.a n = P12139746021595574787.a (n - 1) + P12139746021595574787.a (n - 3) - P12139746021595574787.a (n - 4) := by
        have hc1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          simp [Nat.cast_sub (show 1 ≤ n by omega)]
        have hc3R : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
          simp [Nat.cast_sub (show 3 ≤ n by omega)]
        have hc4R : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
          simp [Nat.cast_sub (show 4 ≤ n by omega)]
        have hc1Q : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
          simp [Nat.cast_sub (show 1 ≤ n by omega)]
        have hc3Q : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
          simp [Nat.cast_sub (show 3 ≤ n by omega)]
        have hc4Q : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
          simp [Nat.cast_sub (show 4 ≤ n by omega)]
        have hA : Real.sin ((2 * ((n : ℝ) + 1)) * Real.pi / 3) = Real.sin ((2 * (((n : ℝ) - 3) + 1)) * Real.pi / 3) := by
          have e : (2 * ((n : ℝ) + 1)) * Real.pi / 3 = (2 * (((n : ℝ) - 3) + 1)) * Real.pi / 3 + 2 * Real.pi := by ring
          rw [e, Real.sin_add_two_pi]
        have hB : Real.sin ((2 * (((n : ℝ) - 1) + 1)) * Real.pi / 3) = Real.sin ((2 * (((n : ℝ) - 4) + 1)) * Real.pi / 3) := by
          have e : (2 * (((n : ℝ) - 1) + 1)) * Real.pi / 3 = (2 * (((n : ℝ) - 4) + 1)) * Real.pi / 3 + 2 * Real.pi := by ring
          rw [e, Real.sin_add_two_pi]
        simp only [P12139746021595574787.a, SequenceMachineLib.memo_apply]
        rw [hc1R, hc3R, hc4R, hc1Q, hc3Q, hc4Q, hA, hB]
        push_cast
        ring
      rw [hb_rec]
      push_cast
      rw [ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
      exact hf_rec.symm
  intro n
  simp only [A047220, Nat.add_sub_cancel]
  exact (key n).symm
