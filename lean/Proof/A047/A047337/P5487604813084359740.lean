import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*A002266(n)+n` -/
theorem A047337.P5487604813084359740.correct : A047337.P5487604813084359740.Spec := by
  intro n
  obtain ⟨q, r, hr, hn⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r := ⟨n / 5, n % 5, by omega, by omega⟩
  subst hn
  have hrq : (r : ℚ) < 5 := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
  have h1 : A002266 (5 * q + r) = (q : ℤ) := by
    show ⌊((5 * q + r : ℕ) : ℚ) / 5⌋ = (q : ℤ)
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hInner : ⌊(6 * ((5 * q + r : ℕ) : ℚ)) / 5⌋ = ((6 * q + r : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have h2 : A047337.P7049335754857642427.a (5 * q + r) = ((7 * q + r : ℕ) : ℤ) := by
    show ⌊(7 : ℚ) / 6 * (⌊(6 * ((5 * q + r : ℕ) : ℚ)) / 5⌋ : ℚ)⌋ = ((7 * q + r : ℕ) : ℤ)
    rw [hInner, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  show 2 * A002266 (5 * q + r) + ((5 * q + r : ℕ) : ℤ) = A047337.P7049335754857642427.a (5 * q + r)
  rw [h1, h2]
  push_cast
  ring
