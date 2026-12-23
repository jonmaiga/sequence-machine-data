import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-15-3*cos(2*(n+1)*π/3)+sqrt(3)*sin(2*π*(n+1)/3))/9` -/
theorem A047391.P5816092600522105916.correct : A047391.P5816092600522105916.Spec := by
  intro n
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), ?_⟩
    have h := Nat.mod_add_div n 3
    omega
  have hdef : ∀ m : ℕ, P5816092600522105916.a m =
      (((21 * (m + 1) : ℤ) - 15 : ℝ) - 3 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) + Real.sqrt (3 : ℝ) * Real.sin (2 * Real.pi * (m + 1 : ℝ) / 3)) / 9 := by
    intro m
    rfl
  have hR : ∀ m : ℕ, A047391 (m + 1) =
      (m : ℤ) + ⌊((4 * (m + 1) : ℤ) - 1 : ℚ) / 3⌋ := by
    intro m
    rfl
  have hA : A047391 ((3 * k + r) + 1) = 7 * (k : ℤ) + 2 * (r : ℤ) + 1 := by
    rw [hR (3 * k + r)]
    rw [show (7 * (k : ℤ) + 2 * (r : ℤ) + 1) =
        ((3 * k + r : ℕ) : ℤ) + (4 * (k : ℤ) + (r : ℤ) + 1) by push_cast; ring]
    congr 1
    rw [Int.floor_eq_iff]
    have hk : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    have hr3 : (r : ℚ) < 3 := by exact_mod_cast hr
    push_cast
    constructor <;> linarith
  have hcos_per : ∀ (t : ℕ) (x : ℝ),
      Real.cos (x + (t : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) =
          (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsin_per : ∀ (t : ℕ) (x : ℝ),
      Real.sin (x + (t : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) =
          (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.sin_add_two_pi, ih]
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
  have hterm0 : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 / 2 := by
    have e : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2 := by ring
    rw [e, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hterm1 : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(3 / 2 : ℝ) := by
    have e : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -((Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2) := by ring
    rw [e, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hcosθ : Real.cos (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.cos (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hcos_per k]
  have hsinθ : Real.sin (2 * Real.pi * (((3 * k + r : ℕ) : ℝ) + 1) / 3) =
      Real.sin (2 * Real.pi * ((r : ℝ) + 1) / 3) := by
    have e : 2 * Real.pi * (((3 * k + r : ℕ) : ℝ) + 1) / 3 =
        (2 * Real.pi * ((r : ℝ) + 1) / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hsin_per k]
  rw [hdef (3 * k + r), hA, hcosθ, hsinθ]
  interval_cases r
  · simp only [Nat.cast_zero]
    have eangc : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
    have eangs : 2 * Real.pi * ((0 : ℝ) + 1) / 3 = 2 * Real.pi / 3 := by ring
    rw [eangc, eangs, hcos23, hsin23, hterm0]
    push_cast
    ring
  · simp only [Nat.cast_one]
    have eangc : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
    have eangs : 2 * Real.pi * ((1 : ℝ) + 1) / 3 = 4 * Real.pi / 3 := by ring
    rw [eangc, eangs, hcos43, hsin43, hterm1]
    push_cast
    ring
  · simp only [Nat.cast_ofNat]
    have eangc : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
    have eangs : 2 * Real.pi * ((2 : ℝ) + 1) / 3 = 2 * Real.pi := by ring
    rw [eangc, eangs, Real.cos_two_pi, Real.sin_two_pi]
    push_cast
    ring
