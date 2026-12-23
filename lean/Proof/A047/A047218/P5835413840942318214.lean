import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(2, and(1, n))]-2` -/
theorem A047218.P5835413840942318214.correct : A047218.P5835413840942318214.Spec := by
  intro n
  have hland_even : ∀ t : ℕ, Nat.land 1 (2 * t) = 0 := by
    intro t
    have hmod : (2 * t) % 2 = 0 := by omega
    simp [hmod]
  have hland_odd : ∀ t : ℕ, Nat.land 1 (2 * t + 1) = 1 := by
    intro t
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    simp [hmod]
  have hlor_zero : Nat.lor 2 0 = 2 := by decide
  have hlor_one : Nat.lor 2 1 = 3 := by decide
  have hf_even : ∀ t : ℕ, P5835413840942318214.f1 (2 * t) = 2 := by
    intro t
    simp only [P5835413840942318214.f1, SequenceMachineLib.memo_apply, hland_even t, hlor_zero]
  have hf_odd : ∀ t : ℕ, P5835413840942318214.f1 (2 * t + 1) = 3 := by
    intro t
    simp only [P5835413840942318214.f1, SequenceMachineLib.memo_apply, hland_odd t, hlor_one]
  have hf_even_floor : ∀ t : ℕ, ⌊(5 * (((2 * t : ℕ) : ℚ) + 1)) / 2⌋ = 5 * (t : ℤ) + 2 := by
    intro t
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hf_odd_floor : ∀ t : ℕ, ⌊(5 * (((2 * t + 1 : ℕ) : ℚ) + 1)) / 2⌋ = 5 * (t : ℤ) + 5 := by
    intro t
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hA_even : ∀ t : ℕ, A047218 (2 * t + 1) = 5 * (t : ℤ) := by
    intro t
    have hsub : 2 * t + 1 - 1 = 2 * t := by omega
    simp only [A047218, A047218.P12362791311827323868.a, SequenceMachineLib.memo_apply, hsub, hf_even_floor t]
    ring
  have hA_odd : ∀ t : ℕ, A047218 (2 * t + 1 + 1) = 5 * (t : ℤ) + 3 := by
    intro t
    have hsub : 2 * t + 1 + 1 - 1 = 2 * t + 1 := by omega
    simp only [A047218, A047218.P12362791311827323868.a, SequenceMachineLib.memo_apply, hsub, hf_odd_floor t]
    ring
  induction n with
  | zero =>
    show P5835413840942318214.a 0 = A047218 (2 * 0 + 1)
    rw [hA_even 0]
    simp [P5835413840942318214.a, P5835413840942318214.f1]
  | succ k ih =>
    have ha : P5835413840942318214.a (k + 1)
        = P5835413840942318214.a k + (P5835413840942318214.f1 (k + 1) : ℤ) := by
      simp only [P5835413840942318214.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
      push_cast
      ring
    by_cases hk : k % 2 = 0
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = 2 * t := ⟨k / 2, by omega⟩
      rw [hA_even t] at ih
      rw [ha, hf_odd t, ih, hA_odd t]
      push_cast
      ring
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = 2 * t + 1 := ⟨k / 2, by omega⟩
      rw [hA_odd t] at ih
      have hsucc : 2 * t + 1 + 1 = 2 * (t + 1) := by ring
      rw [hsucc] at ha
      rw [hsucc]
      rw [ha, hf_even (t + 1), ih, hA_even (t + 1)]
      push_cast
      ring
