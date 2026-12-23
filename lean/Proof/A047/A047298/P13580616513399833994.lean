import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-4)+7` with `a(0)=1, a(1)=3, a(2)=4, a(3)=6` -/
theorem A047298.P13580616513399833994.correct : A047298.P13580616513399833994.Spec := by
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  have hR : ∀ k : ℕ, A047298 (k + 1) = ⌈(⌈(7 * (k : ℚ) + 2) / 2⌉ : ℚ) / 2⌉ := by
    intro k
    simp [A047298, A047298.P550719812268701662.a]
  by_cases hn : n < 4
  · interval_cases n <;> norm_num [P13580616513399833994.a, A047298, A047298.P550719812268701662.a, SequenceMachineLib.rec_of_lt, SequenceMachineLib.memo_apply]
  · push_neg at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have hrec : P13580616513399833994.a (m + 4) = P13580616513399833994.a m + 7 := by
      unfold P13580616513399833994.a
      rw [SequenceMachineLib.rec_of_le _ _ (by show (4 : ℕ) ≤ m + 4; omega)]
      simp only [Nat.add_sub_cancel]
      rw [if_pos (show m < m + 4 by omega)]
    have hshift : A047298 (m + 4 + 1) = A047298 (m + 1) + 7 := by
      have houter : ∀ y : ℤ, ⌈(((y + 14 : ℤ) : ℚ) / 2)⌉ = ⌈((y : ℚ) / 2)⌉ + 7 := by
        intro y
        have heq : (((y + 14 : ℤ) : ℚ) / 2) = ((y : ℚ) / 2) + ((7 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [heq]
        simp
      rw [hR (m + 4), hR m]
      have hI : ⌈((7 * (((m + 4 : ℕ) : ℚ)) + 2) / 2)⌉ = ⌈((7 * (m : ℚ) + 2) / 2)⌉ + 14 := by
        have heq : (7 * (((m + 4 : ℕ) : ℚ)) + 2) / 2 = (7 * (m : ℚ) + 2) / 2 + ((14 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [heq]
        simp
      rw [hI, houter]
    have ih_m := ih m (by omega)
    have hcast : ((P13580616513399833994.a (m + 4) : ℕ) : ℤ) = A047298 (m + 1) + 7 := by
      rw [hrec]
      push_cast
      rw [ih_m]
    rw [hcast, hshift]
