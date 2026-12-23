import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(n^6)%6]` -/
theorem A047217.P16017006735133556238.correct : A047217.P16017006735133556238.Spec := by
  unfold P16017006735133556238.Spec
  have hf : ∀ j : ℕ, P16017006735133556238.f1 j =
      if j = 0 then 0 else if j % 3 = 0 then 3 else 1 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp [P16017006735133556238.f1, SequenceMachineLib.digitalRoot]
    · have hne : ((j : ℤ) ^ 6) ≠ 0 := by
        apply pow_ne_zero
        exact_mod_cast hj0
      have habs : ((j : ℤ) ^ 6).natAbs = j ^ 6 := by simp
      have hpos : 0 < j ^ 6 := by
        apply pow_pos
        omega
      have hpow : (j ^ 6) % 9 = (j % 9) ^ 6 % 9 := by rw [Nat.pow_mod]
      simp only [P16017006735133556238.f1, SequenceMachineLib.memo_apply]
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne, habs, if_neg hj0]
      by_cases hr : j % 3 = 0
      · rw [if_pos hr]
        rcases (by omega : j % 9 = 0 ∨ j % 9 = 1 ∨ j % 9 = 2 ∨ j % 9 = 3 ∨
            j % 9 = 4 ∨ j % 9 = 5 ∨ j % 9 = 6 ∨ j % 9 = 7 ∨ j % 9 = 8)
          with h | h | h | h | h | h | h | h | h <;>
          rw [h] at hpow <;> norm_num at hpow <;> omega
      · rw [if_neg hr]
        rcases (by omega : j % 9 = 0 ∨ j % 9 = 1 ∨ j % 9 = 2 ∨ j % 9 = 3 ∨
            j % 9 = 4 ∨ j % 9 = 5 ∨ j % 9 = 6 ∨ j % 9 = 7 ∨ j % 9 = 8)
          with h | h | h | h | h | h | h | h | h <;>
          rw [h] at hpow <;> norm_num at hpow <;> omega
  have hclosed : ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), P16017006735133556238.f1 j) =
        n + 2 * (n / 3) := by
    intro n
    induction n with
    | zero => simp [hf 0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hf (n + 1),
        if_neg (by omega : ¬ (n + 1 = 0))]
      by_cases hr : (n + 1) % 3 = 0
      · rw [if_pos hr]; omega
      · rw [if_neg hr]; omega
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 3⌋ = ((k / 3 : ℕ) : ℤ) := by
    intro k
    have h1 : 3 * (k / 3) ≤ k := by omega
    have h2 : k < 3 * (k / 3 + 1) := by omega
    rw [Int.floor_eq_iff]
    constructor
    · simp only [Int.cast_natCast]
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have h1q : ((3 * (k / 3) : ℕ) : ℚ) ≤ ((k : ℕ) : ℚ) := by
        exact_mod_cast h1
      push_cast at h1q
      linarith
    · simp only [Int.cast_natCast]
      rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have h2q : ((k : ℕ) : ℚ) < ((3 * (k / 3 + 1) : ℕ) : ℚ) := by
        exact_mod_cast h2
      push_cast at h2q
      linarith
  intro n
  simp only [P16017006735133556238.a, SequenceMachineLib.memo_apply]
  rw [hclosed n]
  simp only [A047217, P5680528817059073200.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor n]
  push_cast
  ring
