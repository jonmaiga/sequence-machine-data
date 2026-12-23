import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*floor(n/5)+n%5` -/
theorem A047337.P9991431914722511407.correct : A047337.P9991431914722511407.Spec := by
  intro n
  obtain ⟨q, r, hr, hn⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r := ⟨n / 5, n % 5, Nat.mod_lt n (by norm_num), by omega⟩
  subst hn
  have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
  have hr5 : (r : ℚ) < 5 := by exact_mod_cast hr
  have hmod : (5 * q + r) % 5 = r := by omega
  have h1 : ⌊((5 * q + r : ℕ) : ℚ) / 5⌋ = (q : ℤ) := by
    have heq : ((5 * q + r : ℕ) : ℚ) / 5 = (q : ℚ) + (r : ℚ) / 5 := by push_cast; ring
    rw [heq, Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have h2 : ⌊(6 * ((5 * q + r : ℕ) : ℚ)) / 5⌋ = 6 * (q : ℤ) + (r : ℤ) := by
    have heq : (6 * ((5 * q + r : ℕ) : ℚ)) / 5 = 6 * (q : ℚ) + 6 * (r : ℚ) / 5 := by push_cast; ring
    rw [heq, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  simp only [P9991431914722511407.a, A047337, P7049335754857642427.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [h1, h2, hmod]
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith
