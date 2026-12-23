import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(2*n/tanh(log(3)))` -/
theorem A047218.P5329520558912956173.correct : A047218.P5329520558912956173.Spec := by
  intro n
  have htanh : Real.tanh (Real.log 3) = 4 / 5 := by
    have h3 : (0 : ℝ) < 3 := by norm_num
    have hexp : Real.exp (Real.log (3 : ℝ)) = 3 := Real.exp_log h3
    have hexpn : Real.exp (-Real.log (3 : ℝ)) = 1 / 3 := by
      rw [Real.exp_neg, hexp]
      norm_num
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hexp, hexpn]
    norm_num
  have hx : (2 * (n : ℝ)) / Real.tanh (Real.log 3) = 5 * (n : ℝ) / 2 := by
    rw [htanh]
    ring
  simp only [P5329520558912956173.a, A047218, A047218.P12362791311827323868.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hx]
  have hnn : (0 : ℝ) ≤ 5 * (n : ℝ) / 2 := by positivity
  unfold SequenceMachineLib.roundAway
  rw [if_pos hnn]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hreal : ⌊5 * (((k + k : ℕ) : ℝ)) / 2 + 1 / 2⌋ = 5 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hrat : ⌊5 * ((((k + k : ℕ) : ℚ)) + 1) / 2⌋ = 5 * (k : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hreal, hrat]
    ring
  · have hreal : ⌊5 * (((2 * k + 1 : ℕ) : ℝ)) / 2 + 1 / 2⌋ = 5 * (k : ℤ) + 3 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hrat : ⌊5 * ((((2 * k + 1 : ℕ) : ℚ)) + 1) / 2⌋ = 5 * (k : ℤ) + 5 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hreal, hrat]
    ring
