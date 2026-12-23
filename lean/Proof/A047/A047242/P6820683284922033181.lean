import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-8-cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/3` -/
theorem A047242.P6820683284922033181.correct : A047242.P6820683284922033181.Spec := by
  intro n
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), ?_⟩
    have h := Nat.mod_add_div n 3
    omega
  have hdef : ∀ m : ℕ, P6820683284922033181.a m =
      (((6 * (m + 1) : ℤ) - 8 : ℝ) - Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) +
        Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 3 := by
    intro m
    rfl
  have hR : ∀ m : ℕ, A047242 (m + 1) =
      (m : ℤ) + ⌊(m : ℚ) / 3⌋ + ⌊((2 * (m + 1) : ℤ) - 2 : ℚ) / 3⌋ := by
    intro m
    rfl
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
  have hsqrt : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hsint0 : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 / 2 := by
    have e : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2 := by ring
    rw [e, hsqrt]
  have hsint1 : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(3 / 2 : ℝ) := by
    have e : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -((Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2) := by ring
    rw [e, hsqrt]
  have hf1 : ⌊(((3 * k + r : ℕ) : ℚ) / 3)⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    have hkQ : (0 : ℚ) ≤ (k : ℚ) := by positivity
    have hrQ : (0 : ℚ) ≤ (r : ℚ) := by positivity
    have hr3Q : (r : ℚ) < 3 := by exact_mod_cast hr
    push_cast
    constructor <;> linarith
  have hf20 : ⌊((2 * (((3 * k + 0 : ℕ) : ℤ) + 1) : ℤ) - 2 : ℚ) / 3⌋ = 2 * (k : ℤ) := by
    rw [Int.floor_eq_iff]
    have hkQ : (0 : ℚ) ≤ (k : ℚ) := by positivity
    push_cast
    constructor <;> linarith
  have hf21 : ⌊((2 * (((3 * k + 1 : ℕ) : ℤ) + 1) : ℤ) - 2 : ℚ) / 3⌋ = 2 * (k : ℤ) := by
    rw [Int.floor_eq_iff]
    have hkQ : (0 : ℚ) ≤ (k : ℚ) := by positivity
    push_cast
    constructor <;> linarith
  have hf22 : ⌊((2 * (((3 * k + 2 : ℕ) : ℤ) + 1) : ℤ) - 2 : ℚ) / 3⌋ = 2 * (k : ℤ) + 1 := by
    rw [Int.floor_eq_iff]
    have hkQ : (0 : ℚ) ≤ (k : ℚ) := by positivity
    push_cast
    constructor <;> linarith
  have hcosθ : Real.cos (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.cos (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hcos_per k]
  have hsinθ : Real.sin (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.sin (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hsin_per k]
  rw [hdef (3 * k + r), hR (3 * k + r), hf1, hcosθ, hsinθ]
  interval_cases r
  · rw [hf20]
    simp only [Nat.cast_zero]
    have eang : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
    rw [eang, hcos23, hsin23, hsint0]
    push_cast
    ring
  · rw [hf21]
    simp only [Nat.cast_one]
    have eang : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
    rw [eang, hcos43, hsin43, hsint1]
    push_cast
    ring
  · rw [hf22]
    simp only [Nat.cast_ofNat]
    have eang : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
    rw [eang, Real.cos_two_pi, Real.sin_two_pi]
    push_cast
    ring
