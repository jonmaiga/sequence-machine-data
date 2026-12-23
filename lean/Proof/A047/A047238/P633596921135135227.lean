import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, 3*n)-1` -/
theorem A047238.P633596921135135227.correct : A047238.P633596921135135227.Spec := by
  unfold P633596921135135227.Spec
  intro n
  have hk1 : n + 1 - 1 = n := by omega
  simp only [P633596921135135227.a, A047238, A047238.P14260397073045125418.a, SequenceMachineLib.memo_apply, hk1]
  push_cast
  have hlor_even : ∀ t : ℕ, Nat.lor 1 (2 * t) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * t)).testBit i = (2 * t + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * t) / 2 = t := by omega
        have h2 : (2 * t + 1) / 2 = t := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  have hlor_odd : ∀ t : ℕ, Nat.lor 1 (2 * t + 1) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * t + 1)).testBit i = (2 * t + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * t + 1) / 2 = t := by omega
        simp only [Nat.testBit_succ, h0, h1]
        simp
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h3 : 3 * n = 2 * (3 * k) := by omega
    have hf : ⌊(3 * (n : ℚ)) / 2⌋ = ((3 * k : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      have hcast : (n : ℚ) = 2 * (k : ℚ) := by
        rw [hk]
        push_cast
        ring
      rw [hcast]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [h3, hlor_even, hf]
    push_cast
    ring
  · have h3 : 3 * n = 2 * (3 * k + 1) + 1 := by omega
    have hf : ⌊(3 * (n : ℚ)) / 2⌋ = ((3 * k + 1 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      have hcast : (n : ℚ) = 2 * (k : ℚ) + 1 := by
        rw [hk]
        push_cast
        ring
      rw [hcast]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [h3, hlor_odd, hf]
    push_cast
    ring
