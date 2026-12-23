import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(3*or(1, 2*n)/5)` -/
theorem A047253.P13908378514279283249.correct : A047253.P13908378514279283249.Spec := by
  intro n
  have hlor : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  obtain ⟨q, r, hr, hn⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r := ⟨n / 5, n % 5, Nat.mod_lt n (by norm_num), by omega⟩
  subst hn
  have hr4 : r ≤ 4 := by omega
  have hr4q : (r : ℚ) ≤ 4 := by exact_mod_cast hr4
  have hr0q : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
  simp only [P13908378514279283249.a, A047253, P308557480160559524.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  simp only [hlor]
  simp only [SequenceMachineLib.roundAway]
  have hx : (0 : ℚ) ≤ 3 * (((2 * (5 * q + r) + 1 : ℕ) : ℚ) / 5) := by positivity
  rw [if_pos hx]
  have hR : ⌊(((5 * q + r : ℕ) : ℚ) + 5) / 5⌋ = (q : ℤ) + 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hR, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith
