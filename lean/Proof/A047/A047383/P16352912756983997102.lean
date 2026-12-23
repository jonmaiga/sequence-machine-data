import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[7-a(n-1)]` with `a(0)=1, a(1)=4` -/
theorem A047383.P16352912756983997102.correct : A047383.P16352912756983997102.Spec := by
  have h0 : P16352912756983997102.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 4] (fun n f1 => 7 - f1 (n - 1)) (n := 0) (by decide)
    simpa [P16352912756983997102.f1] using h
  have h1 : P16352912756983997102.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 4] (fun n f1 => 7 - f1 (n - 1)) (n := 1) (by decide)
    simpa [P16352912756983997102.f1] using h
  have hstep : ∀ n : ℕ, 2 ≤ n → P16352912756983997102.f1 n = 7 - P16352912756983997102.f1 (n - 1) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 4] (fun n f1 => 7 - f1 (n - 1)) (n := n) (by simpa using hn)
    have hlt : n - 1 < n := by omega
    simpa [P16352912756983997102.f1, hlt] using h
  have hf : ∀ k : ℕ, P16352912756983997102.f1 (2 * k + 1) = 4 ∧ P16352912756983997102.f1 (2 * k + 2) = 3 := by
    intro k
    induction k with
    | zero =>
      have hf2 : P16352912756983997102.f1 2 = 3 := by
        have hs := hstep 2 (by omega)
        rw [show (2 : ℕ) - 1 = 1 by omega, h1] at hs
        rw [hs]
        norm_num
      exact ⟨h1, hf2⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
      have e2 : 2 * (k + 1) + 2 = 2 * k + 4 := by ring
      rw [e1, e2]
      have g1 : P16352912756983997102.f1 (2 * k + 3) = 4 := by
        have hs := hstep (2 * k + 3) (by omega)
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, ih2] at hs
        rw [hs]
        norm_num
      have g2 : P16352912756983997102.f1 (2 * k + 4) = 3 := by
        have hs := hstep (2 * k + 4) (by omega)
        rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega, g1] at hs
        rw [hs]
        norm_num
      exact ⟨g1, g2⟩
  have hsum_even : ∀ k : ℕ, (∑ j ∈ Finset.range (2 * k + 1), P16352912756983997102.f1 j) = 7 * (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ, h0]
    | succ k ih =>
      have e0 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [e0, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rw [show (2 * k + 1) + 1 = 2 * k + 2 by ring, (hf k).2, (hf k).1]
      push_cast
      ring
  have hsum_odd : ∀ k : ℕ, (∑ j ∈ Finset.range (2 * k + 2), P16352912756983997102.f1 j) = 7 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ, h0, h1]
    | succ k ih =>
      have e0 : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by ring
      rw [e0, Finset.sum_range_succ, Finset.sum_range_succ, ih, (hf k).2]
      rw [show (2 * k + 2) + 1 = 2 * (k + 1) + 1 by ring, (hf (k + 1)).1]
      push_cast
      ring
  intro n
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    simp only [A047383.P16352912756983997102.a, A047383, A047383.P13166064916328592741.a, SequenceMachineLib.memo_apply, hsub]
    rw [hsum_even k]
    symm
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  · subst hk
    have hsub : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
    simp only [A047383.P16352912756983997102.a, A047383, A047383.P13166064916328592741.a, SequenceMachineLib.memo_apply, hsub]
    rw [show (2 * k + 1) + 1 = 2 * k + 2 by ring, hsum_odd k]
    symm
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
