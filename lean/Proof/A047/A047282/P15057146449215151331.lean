import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-12+3*cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047282.P15057146449215151331.correct : A047282.P15057146449215151331.Spec := by
  intro n
  obtain ⟨k, r, hr, hN⟩ : ∃ k r : ℕ, r < 3 ∧ n + 1 = 3 * k + r := by
    refine ⟨(n + 1) / 3, (n + 1) % 3, Nat.mod_lt _ (by norm_num), ?_⟩
    have h := Nat.mod_add_div (n + 1) 3
    omega
  have hdef : ∀ m : ℕ, P15057146449215151331.a m =
      ((((21 * (m + 1) : ℤ) - 12 : ℝ) + 3 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) + Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3))) / 9 := by
    intro m
    rfl
  have hR : ∀ m : ℕ, A047282 (m + 1) =
      (2 * (m + 1) : ℤ) - 1 + ⌊(m + 1 : ℚ) / 3⌋ := by
    intro m
    rfl
  have hnR : (n : ℝ) + 1 = 3 * (k : ℝ) + (r : ℝ) := by
    have h2 : ((n + 1 : ℕ) : ℝ) = ((3 * k + r : ℕ) : ℝ) := by rw [hN]
    push_cast at h2
    linarith
  have hnQ : (n : ℚ) + 1 = 3 * (k : ℚ) + (r : ℚ) := by
    have h2 : ((n + 1 : ℕ) : ℚ) = ((3 * k + r : ℕ) : ℚ) := by rw [hN]
    push_cast at h2
    linarith
  have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
  have hr3 : (r : ℚ) < 3 := by exact_mod_cast hr
  have hfloor : ⌊(n + 1 : ℚ) / 3⌋ = (k : ℤ) := by
    rw [hnQ, Int.floor_eq_iff]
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
  have hs3 : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hterm1 : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 / 2 := by
    have e : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        (Real.sqrt (3 : ℝ) ^ 2) / 2 := by ring
    rw [e, hs3]
  have hterm2 : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(3 / 2 : ℝ) := by
    have e : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -((Real.sqrt (3 : ℝ) ^ 2) / 2) := by ring
    rw [e, hs3]
  have hcosθ : Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) =
      Real.cos (2 * (r : ℝ) * Real.pi / 3) := by
    have e : (2 * (n + 1) : ℝ) * Real.pi / 3 =
        (2 * (r : ℝ) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      rw [hnR]
      ring
    rw [e]
    exact hcos_per k _
  have hsinθ : Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3) =
      Real.sin (2 * (r : ℝ) * Real.pi / 3) := by
    have e : (2 * (n + 1) : ℝ) * Real.pi / 3 =
        (2 * (r : ℝ) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      rw [hnR]
      ring
    rw [e]
    exact hsin_per k _
  rw [hdef n, hR n, hfloor, hcosθ, hsinθ]
  push_cast
  rw [hnR]
  interval_cases r
  · simp only [Nat.cast_zero]
    have eang : 2 * (0 : ℝ) * Real.pi / 3 = 0 := by ring
    rw [eang, Real.cos_zero, Real.sin_zero]
    ring
  · simp only [Nat.cast_one]
    have eang : 2 * (1 : ℝ) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
    rw [eang, hcos23, hsin23, hterm1]
    ring
  · simp only [Nat.cast_ofNat]
    have eang : 2 * (2 : ℝ) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
    rw [eang, hcos43, hsin43, hterm2]
    ring
