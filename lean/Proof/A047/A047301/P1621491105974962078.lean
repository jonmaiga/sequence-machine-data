import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[((2+n)%5)%2]+n` -/
theorem A047301.P1621491105974962078.correct : A047301.P1621491105974962078.Spec := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n IH
  by_cases hn : n < 5
  · interval_cases n <;> norm_num [P1621491105974962078.a, P1621491105974962078.f1, A047301, P17165125313469114457.a, SequenceMachineLib.roundAway, Finset.sum_range_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have IHm := IH m (by omega)
    have hfive : P1621491105974962078.f1 (m + 1) + P1621491105974962078.f1 (m + 2) + P1621491105974962078.f1 (m + 3) + P1621491105974962078.f1 (m + 4) + P1621491105974962078.f1 (m + 5) = 2 := by
      have hlt : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
      have hcases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
      rcases hcases with h | h | h | h | h <;> simp only [P1621491105974962078.f1, SequenceMachineLib.memo_apply] <;> omega
    have hLnat : P1621491105974962078.a (m + 5) = P1621491105974962078.a m + 7 := by
      simp only [P1621491105974962078.a, SequenceMachineLib.memo_apply]
      have hexpand : (∑ j ∈ Finset.range (m + 5 + 1), P1621491105974962078.f1 j) = (∑ j ∈ Finset.range (m + 1), P1621491105974962078.f1 j) + (P1621491105974962078.f1 (m + 1) + P1621491105974962078.f1 (m + 2) + P1621491105974962078.f1 (m + 3) + P1621491105974962078.f1 (m + 4) + P1621491105974962078.f1 (m + 5)) := by
        rw [show m + 5 + 1 = m + 1 + 1 + 1 + 1 + 1 + 1 by ring]
        simp only [Finset.sum_range_succ]
        ring
      omega
    have hL : (P1621491105974962078.a (m + 5) : ℤ) = (P1621491105974962078.a m : ℤ) + 7 := by
      exact_mod_cast hLnat
    have hR : P17165125313469114457.a (m + 5) = P17165125313469114457.a m + 7 := by
      simp only [P17165125313469114457.a, SequenceMachineLib.memo_apply, SequenceMachineLib.roundAway]
      push_cast
      have hx1 : (0 : ℚ) ≤ (1 + 7 * (m : ℚ)) / 5 := by positivity
      have hx2 : (0 : ℚ) ≤ (1 + 7 * ((m : ℚ) + 5)) / 5 := by positivity
      rw [if_pos hx2, if_pos hx1]
      have harg : (1 + 7 * ((m : ℚ) + 5)) / 5 + 1 / 2 = ((1 + 7 * (m : ℚ)) / 5 + 1 / 2) + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
      rw [harg]
      simp only [Int.floor_add_one]
      ring
    have hRmain : A047301 (m + 5 + 1) = A047301 (m + 1) + 7 := by
      simp only [A047301, Nat.add_sub_cancel]
      exact hR
    rw [hL, IHm, hRmain]
