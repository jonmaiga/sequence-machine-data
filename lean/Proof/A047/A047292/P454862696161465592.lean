import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[((n+2)%3)!]+n` -/
theorem A047292.P454862696161465592.correct : A047292.P454862696161465592.Spec := by
  unfold P454862696161465592.Spec
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> norm_num [P454862696161465592.a, P454862696161465592.f1, A047292, A047292.P3975331011880897353.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have ihm := ih m (by omega)
      have hfloor : ⌊((7 * ((m + 3) + 1) : ℤ) - 1 : ℚ) / 3⌋ = ⌊((7 * (m + 1) : ℤ) - 1 : ℚ) / 3⌋ + 7 := by
        have heq : (((7 * ((m + 3) + 1) : ℤ) - 1 : ℚ) / 3) = (((7 * (m + 1) : ℤ) - 1 : ℚ) / 3) + ((7 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [heq, Int.floor_add_intCast]
      have hf0 : Nat.factorial 0 = 1 := rfl
      have hf1 : Nat.factorial 1 = 1 := rfl
      have hf2 : Nat.factorial 2 = 2 := rfl
      simp only [P454862696161465592.a, P454862696161465592.f1, A047292, A047292.P3975331011880897353.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_zero] at ihm ⊢
      push_cast at hfloor ⊢
      rw [hfloor]
      have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
        have hlt := Nat.mod_lt m (show 0 < 3 by norm_num)
        omega
      rcases hm3 with h | h | h
      · have e0 : (m + 2) % 3 = 2 := by omega
        have e1 : (m + 1 + 2) % 3 = 0 := by omega
        have e2 : (m + 2 + 2) % 3 = 1 := by omega
        have e3 : (m + 3 + 2) % 3 = 2 := by omega
        simp only [e0, e1, e2, e3, hf0, hf1, hf2] at ihm ⊢
        push_cast at ihm ⊢
        linarith
      · have e0 : (m + 2) % 3 = 0 := by omega
        have e1 : (m + 1 + 2) % 3 = 1 := by omega
        have e2 : (m + 2 + 2) % 3 = 2 := by omega
        have e3 : (m + 3 + 2) % 3 = 0 := by omega
        simp only [e0, e1, e2, e3, hf0, hf1, hf2] at ihm ⊢
        push_cast at ihm ⊢
        linarith
      · have e0 : (m + 2) % 3 = 1 := by omega
        have e1 : (m + 1 + 2) % 3 = 2 := by omega
        have e2 : (m + 2 + 2) % 3 = 0 := by omega
        have e3 : (m + 3 + 2) % 3 = 1 := by omega
        simp only [e0, e1, e2, e3, hf0, hf1, hf2] at ihm ⊢
        push_cast at ihm ⊢
        linarith
