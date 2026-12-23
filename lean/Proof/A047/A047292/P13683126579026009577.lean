import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(2, (n+1)%3)]-1` -/
theorem A047292.P13683126579026009577.correct : A047292.P13683126579026009577.Spec := by
  intro n
  have hf : ∀ m : ℕ, P13683126579026009577.f1 m = if m % 3 = 0 then 3 else 2 := by
    intro m
    simp only [P13683126579026009577.f1, SequenceMachineLib.memo_apply]
    have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm with h | h | h
    · have h2 : (m + 1) % 3 = 1 := by omega
      rw [h2, if_pos h]; decide
    · have h2 : (m + 1) % 3 = 2 := by omega
      have hne : ¬ m % 3 = 0 := by omega
      rw [h2, if_neg hne]; decide
    · have h2 : (m + 1) % 3 = 0 := by omega
      have hne : ¬ m % 3 = 0 := by omega
      rw [h2, if_neg hne]; decide
  have hfloor : ∀ m : ℕ, ⌊((7 * (m + 1) : ℤ) - 1 : ℚ) / 3⌋ =
      (((7 * m + 6) / 3 : ℕ) : ℤ) := by
    intro m
    have hlo : (3 : ℚ) * (((7 * m + 6) / 3 : ℕ) : ℚ) ≤ 7 * (m : ℚ) + 6 := by
      exact_mod_cast (by omega : 3 * ((7 * m + 6) / 3) ≤ 7 * m + 6)
    have hhi : 7 * (m : ℚ) + 6 < 3 * (((7 * m + 6) / 3 : ℕ) : ℚ) + 3 := by
      exact_mod_cast (by omega : 7 * m + 6 < 3 * ((7 * m + 6) / 3) + 3)
    have he : ((7 * (m + 1) : ℤ) - 1 : ℚ) = 7 * (m : ℚ) + 6 := by
      push_cast
      ring
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    rw [he]
    constructor <;> linarith
  have key : ∀ m : ℕ,
      ((∑ j ∈ Finset.range (m + 1), P13683126579026009577.f1 j : ℕ) : ℤ) - 1 =
        (((7 * m + 6) / 3 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
        have hf0 : P13683126579026009577.f1 0 = 3 := by
          rw [hf 0]; simp
        simp only [Nat.zero_add, Finset.sum_range_one, hf0]
        norm_num
    | succ m ih =>
        have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hm with h | h | h
        · have hne : ¬ (m + 1) % 3 = 0 := by omega
          have hfval : P13683126579026009577.f1 (m + 1) = 2 := by
            rw [hf (m + 1), if_neg hne]
          rw [Finset.sum_range_succ, hfval]
          omega
        · have hne : ¬ (m + 1) % 3 = 0 := by omega
          have hfval : P13683126579026009577.f1 (m + 1) = 2 := by
            rw [hf (m + 1), if_neg hne]
          rw [Finset.sum_range_succ, hfval]
          omega
        · have hpos : (m + 1) % 3 = 0 := by omega
          have hfval : P13683126579026009577.f1 (m + 1) = 3 := by
            rw [hf (m + 1), if_pos hpos]
          rw [Finset.sum_range_succ, hfval]
          omega
  simp only [P13683126579026009577.a, A047292,
    P3975331011880897353.a, SequenceMachineLib.memo_apply]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub, hfloor n]
  exact key n
