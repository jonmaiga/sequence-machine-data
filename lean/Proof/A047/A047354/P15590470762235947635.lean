import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*floor(n/3)+n%3` -/
theorem A047354.P15590470762235947635.correct : A047354.P15590470762235947635.Spec := by
  intro n
  have hstep : ∀ m : ℕ, P2490861339891534541.a (m + 3) = P2490861339891534541.a m + 7 := by
    intro m
    simp only [P2490861339891534541.a, SequenceMachineLib.memo_apply]
    have harg : (2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) = (2 * ((m : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
      push_cast
      ring
    rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    push_cast
    ring
  have aux : ∀ q r : ℕ, r < 3 →
      P2490861339891534541.a (3 * q + r) = ((7 * q + r : ℕ) : ℝ) := by
    intro q r hr
    induction q with
    | zero =>
        simp only [mul_zero, zero_add]
        interval_cases r
        · show (((21 * ((0 : ℕ) + 1) : ℤ) - 33 : ℝ) - 12 * Real.cos ((2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3) + 4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3)) / 9 = ((0 : ℕ) : ℝ)
          have harg : (2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3 = 2 * Real.pi / 3 := by
            push_cast
            ring
          have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
            have h : (2 * Real.pi / 3 : ℝ) = 2 * (Real.pi / 3) := by ring
            rw [h, Real.cos_two_mul, Real.cos_pi_div_three]
            norm_num
          have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
            have h : (2 * Real.pi / 3 : ℝ) = 2 * (Real.pi / 3) := by ring
            rw [h, Real.sin_two_mul, Real.sin_pi_div_three, Real.cos_pi_div_three]
            ring
          rw [harg, hcos2, hsin2]
          have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          linear_combination (2 / 9 : ℝ) * hs
        · show (((21 * ((1 : ℕ) + 1) : ℤ) - 33 : ℝ) - 12 * Real.cos ((2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3) + 4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3)) / 9 = ((1 : ℕ) : ℝ)
          have harg : (2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3 = 4 * Real.pi / 3 := by
            push_cast
            ring
          have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
            have h : (2 * Real.pi / 3 : ℝ) = 2 * (Real.pi / 3) := by ring
            rw [h, Real.cos_two_mul, Real.cos_pi_div_three]
            norm_num
          have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
            have h : (2 * Real.pi / 3 : ℝ) = 2 * (Real.pi / 3) := by ring
            rw [h, Real.sin_two_mul, Real.sin_pi_div_three, Real.cos_pi_div_three]
            ring
          have hcos : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
            have h : (4 * Real.pi / 3 : ℝ) = 2 * (2 * Real.pi / 3) := by ring
            rw [h, Real.cos_two_mul, hcos2]
            norm_num
          have hsin : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
            have h : (4 * Real.pi / 3 : ℝ) = 2 * (2 * Real.pi / 3) := by ring
            rw [h, Real.sin_two_mul, hsin2, hcos2]
            ring
          rw [harg, hcos, hsin]
          have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          linear_combination (-2 / 9 : ℝ) * hs
        · show (((21 * ((2 : ℕ) + 1) : ℤ) - 33 : ℝ) - 12 * Real.cos ((2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3) + 4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3)) / 9 = ((2 : ℕ) : ℝ)
          have harg : (2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3 = 2 * Real.pi := by
            push_cast
            ring
          rw [harg, Real.cos_two_pi, Real.sin_two_pi]
          norm_num
    | succ q ih =>
        have hidx : 3 * (q + 1) + r = (3 * q + r) + 3 := by ring
        rw [hidx, hstep, ih]
        push_cast
        ring
  have hE : P2490861339891534541.a n = ((7 * (n / 3) + n % 3 : ℕ) : ℝ) := by
    have h := aux (n / 3) (n % 3) (Nat.mod_lt n (by norm_num))
    rwa [Nat.div_add_mod] at h
  have hfloorQ : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hmod : (n % 3 : ℕ) < 3 := Nat.mod_lt n (by norm_num)
    have hdecomp : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
      have h2 : ((3 * (n / 3) + n % 3 : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast Nat.div_add_mod n 3
      push_cast at h2
      linarith
    constructor
    · simp only [Int.cast_natCast]
      rw [hdecomp]
      have hm : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by positivity
      linarith
    · simp only [Int.cast_natCast]
      rw [hdecomp]
      have hm : ((n % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hmod
      linarith
  have hround : SequenceMachineLib.roundAway (P2490861339891534541.a n) = ((7 * (n / 3) + n % 3 : ℕ) : ℤ) := by
    rw [hE]
    simp only [SequenceMachineLib.roundAway]
    have hnn : (0 : ℝ) ≤ ((7 * (n / 3) + n % 3 : ℕ) : ℝ) := by positivity
    rw [if_pos hnn, Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  simp only [P15590470762235947635.a, SequenceMachineLib.memo_apply, A047354, Nat.add_sub_cancel]
  rw [hround, hfloorQ]
  push_cast
  ring
