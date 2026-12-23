import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(1-A047360(n+1))` -/
theorem A047354.P5364632766035458455.correct : A047354.P5364632766035458455.Spec := by
  intro n
  have hcosper : ∀ (x : ℝ) (k : ℕ), Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro x k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      show Real.cos (x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = Real.cos x
      have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [heq, Real.cos_add_two_pi, ih]
  have hsinper : ∀ (x : ℝ) (k : ℕ), Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro x k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      show Real.sin (x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = Real.sin x
      have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [heq, Real.sin_add_two_pi, ih]
  have hround : ∀ v : ℤ, 0 ≤ v → SequenceMachineLib.roundAway (v : ℝ) = v := by
    intro v hv
    have hvR : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    show (if 0 ≤ (v : ℝ) then ⌊(v : ℝ) + 1 / 2⌋ else -⌊-(v : ℝ) + 1 / 2⌋) = v
    rw [if_pos hvR, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hcos2 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos4 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h, Real.sin_add_pi, Real.sin_pi_div_three]
  have hss : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hterm1 : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 6 := by
    linarith [hss]
  have hterm2 : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -6 := by
    linarith [hss]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have hf : ∀ r : ℕ, r < 3 → ⌊(((3 * k + r : ℕ) : ℚ) / 3)⌋ = (k : ℤ) := by
    intro r hr
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
    have hr3 : (r : ℚ) < 3 := by exact_mod_cast hr
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hA : ∀ r : ℕ, r < 3 → A047360 (3 * k + r + 1) = 7 * (k : ℤ) + (r : ℤ) + 1 := by
    intro r hr
    have hsub : 3 * k + r + 1 - 1 = 3 * k + r := by omega
    simp only [A047360, A047360.P1163644791764173806.a, SequenceMachineLib.memo_apply, hsub]
    rw [hf r hr]
    push_cast
    ring
  have hL : ∀ r : ℕ, |1 - (7 * (k : ℤ) + (r : ℤ) + 1)| = 7 * (k : ℤ) + (r : ℤ) := by
    intro r
    have hnn : (0 : ℤ) ≤ 7 * (k : ℤ) + (r : ℤ) := by positivity
    rw [abs_of_nonpos (by linarith)]
    ring
  have hR : ∀ m : ℕ, A047354 (m + 1) = SequenceMachineLib.roundAway
      ((((21 * (m + 1) : ℤ) - 33 : ℝ) - 12 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) +
        4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9) := by
    intro m
    rfl
  show |1 - A047360 (3 * k + r + 1)| = A047354 (3 * k + r + 1)
  rw [hA r hr, hL r, hR (3 * k + r)]
  interval_cases r
  · have hθ : (2 * (((3 * k + 0 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        2 * Real.pi / 3 + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [hθ, hcosper, hsinper, hcos2, hsin2, hterm1,
      ← hround (7 * (k : ℤ) + ((0 : ℕ) : ℤ)) (by positivity)]
    congr 1
    push_cast
    ring
  · have hθ : (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        4 * Real.pi / 3 + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [hθ, hcosper, hsinper, hcos4, hsin4, hterm2,
      ← hround (7 * (k : ℤ) + ((1 : ℕ) : ℤ)) (by positivity)]
    congr 1
    push_cast
    ring
  · have hθ : (2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        2 * Real.pi + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [hθ, hcosper, hsinper, Real.cos_two_pi, Real.sin_two_pi,
      ← hround (7 * (k : ℤ) + ((2 : ℕ) : ℤ)) (by positivity)]
    congr 1
    push_cast
    ring
