import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3-and(1, n)]-1` -/
theorem A047211.P11081478784905286167.correct : A047211.P11081478784905286167.Spec := by
  unfold P11081478784905286167.Spec
  intro n
  have hland : ∀ j : ℕ, Nat.land 1 j = j % 2 := by
    intro j
    first
      | omega
      | simp
      | simp [Nat.land_comm]
  have hf : ∀ j : ℕ, P11081478784905286167.f1 j = 3 - ((j % 2 : ℕ) : ℤ) := by
    intro j
    simp [P11081478784905286167.f1, hland j]
  have ha_succ : ∀ m : ℕ, P11081478784905286167.a (m + 1) =
      P11081478784905286167.a m + P11081478784905286167.f1 (m + 1) := by
    intro m
    simp only [P11081478784905286167.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    ring
  have hA : ∀ m : ℕ, P11081478784905286167.a m = (5 * (m : ℤ) + 4) / 2 := by
    intro m
    induction m with
    | zero =>
      norm_num [P11081478784905286167.a, hf, Finset.sum_range_succ]
    | succ m ih =>
      rw [ha_succ m, ih, hf (m + 1)]
      have hpar : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
      rcases hpar with h | h
      · rw [h]
        simp only [Nat.cast_zero]
        push_cast
        omega
      · rw [h]
        simp only [Nat.cast_one]
        push_cast
        omega
  have hR : ∀ m : ℕ, A047211 (m + 1) = (5 * (m : ℤ) + 4) / 2 := by
    intro m
    have hm : A047211 (m + 1) =
        ⌊((5 * (m + 1) : ℤ) - 1 : ℚ) / 2⌋ := by
      simp [A047211, P10684365419196022645.a]
    rw [hm, Int.floor_eq_iff]
    have hd1 : (5 * (m : ℤ) + 4) / 2 * 2 ≤ 5 * (m : ℤ) + 4 := by omega
    have hd2 : 5 * (m : ℤ) + 4 < (5 * (m : ℤ) + 4) / 2 * 2 + 2 := by omega
    refine ⟨?_, ?_⟩
    · have h1q : (((5 * (m : ℤ) + 4) / 2 : ℤ) : ℚ) * 2 ≤
          ((5 * (m : ℤ) + 4 : ℤ) : ℚ) := by exact_mod_cast hd1
      push_cast
      push_cast at h1q
      linarith
    · have h2q : ((5 * (m : ℤ) + 4 : ℤ) : ℚ) <
          (((5 * (m : ℤ) + 4) / 2 : ℤ) : ℚ) * 2 + 2 := by exact_mod_cast hd2
      push_cast
      push_cast at h2q
      linarith
  rw [hA n, hR n]
