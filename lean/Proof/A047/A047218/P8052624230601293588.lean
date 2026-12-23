import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[xor(2, and(1, n))]-2` -/
theorem A047218.P8052624230601293588.correct : A047218.P8052624230601293588.Spec := by
  intro n
  have hA : ∀ m : ℕ, A047218 (m + 1) = ⌊(5 * ((m : ℚ) + 1)) / 2⌋ - 2 := by
    intro m
    simp only [A047218, A047218.P12362791311827323868.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hland : ∀ m : ℕ, Nat.land 1 m = m % 2 := by
    intro m
    first
      | omega
      | exact Nat.land_one_left m
      | simp
  induction n with
  | zero =>
    rw [hA 0]
    norm_num [P8052624230601293588.a, P8052624230601293588.f1,
      SequenceMachineLib.memo_apply]
  | succ k ih =>
    obtain ⟨q, hq⟩ : ∃ q : ℕ, k = 2 * q ∨ k = 2 * q + 1 := ⟨k / 2, by omega⟩
    rcases hq with rfl | rfl
    · have ha : P8052624230601293588.a (2 * q + 1) = P8052624230601293588.a (2 * q) + (P8052624230601293588.f1 (2 * q + 1) : ℤ) := by
        simp only [P8052624230601293588.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
        push_cast
        ring
      have hf : P8052624230601293588.f1 (2 * q + 1) = 3 := by
        have hmod : (2 * q + 1) % 2 = 1 := by omega
        simp only [P8052624230601293588.f1, SequenceMachineLib.memo_apply]
        rw [hland (2 * q + 1), hmod]
        decide
      have e1 : ⌊(5 * (((2 * q : ℕ) : ℚ) + 1)) / 2⌋ = 5 * (q : ℤ) + 2 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have e2 : ⌊(5 * (((2 * q + 1 : ℕ) : ℚ) + 1)) / 2⌋ = 5 * (q : ℤ) + 5 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [ha, ih, hA (2 * q), hA (2 * q + 1), e1, e2, hf]
      push_cast
      ring
    · have ha : P8052624230601293588.a (2 * q + 1 + 1) = P8052624230601293588.a (2 * q + 1) + (P8052624230601293588.f1 (2 * q + 1 + 1) : ℤ) := by
        simp only [P8052624230601293588.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
        push_cast
        ring
      have hf : P8052624230601293588.f1 (2 * q + 1 + 1) = 2 := by
        have hmod : (2 * q + 1 + 1) % 2 = 0 := by omega
        simp only [P8052624230601293588.f1, SequenceMachineLib.memo_apply]
        rw [hland (2 * q + 1 + 1), hmod]
        decide
      have e1 : ⌊(5 * (((2 * q + 1 : ℕ) : ℚ) + 1)) / 2⌋ = 5 * (q : ℤ) + 5 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have e2 : ⌊(5 * (((2 * q + 1 + 1 : ℕ) : ℚ) + 1)) / 2⌋ = 5 * (q : ℤ) + 7 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [ha, ih, hA (2 * q + 1), hA (2 * q + 1 + 1), e1, e2, hf]
      push_cast
      ring
