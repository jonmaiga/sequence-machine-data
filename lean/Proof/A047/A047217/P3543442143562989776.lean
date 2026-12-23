import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(3*n²)/3]` -/
theorem A047217.P3543442143562989776.correct : A047217.P3543442143562989776.Spec := by
  intro n
  have hf1 : ∀ j, P3543442143562989776.f1 j =
      if j = 0 then 0 else if j % 3 = 0 then 3 else 1 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp [P3543442143562989776.f1, SequenceMachineLib.memo_apply,
        SequenceMachineLib.digitalRoot]
    · have hj : 0 < j := Nat.pos_of_ne_zero hj0
      have hmod9 : (3 * j ^ 2) % 9 = (3 * ((j % 9) ^ 2)) % 9 := by
        have h : j ≡ j % 9 [MOD 9] := (Nat.mod_modEq j 9).symm
        exact (Nat.ModEq.refl 3).mul (h.pow 2)
      have habs : (3 * (j : ℤ) ^ 2).natAbs = 3 * j ^ 2 := by
        simp [pow_two, Int.natAbs_mul]
      have hne : (3 * (j : ℤ) ^ 2) ≠ 0 := by
        refine mul_ne_zero (by norm_num) ?_
        exact pow_ne_zero 2 (by exact_mod_cast hj0)
      have hlt9 : j % 9 < 9 := Nat.mod_lt j (by norm_num)
      have hcases : j % 9 = 0 ∨ j % 9 = 1 ∨ j % 9 = 2 ∨ j % 9 = 3 ∨
          j % 9 = 4 ∨ j % 9 = 5 ∨ j % 9 = 6 ∨ j % 9 = 7 ∨ j % 9 = 8 := by omega
      have hminus : (3 * j ^ 2 - 1) % 9 = if j % 3 = 0 then 8 else 2 := by
        rcases hcases with h | h | h | h | h | h | h | h | h <;>
          rw [h] at hmod9 <;>
          norm_num at hmod9 <;>
          split_ifs with hj3 <;>
          omega
      simp only [P3543442143562989776.f1, SequenceMachineLib.memo_apply]
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne, habs, hminus, if_neg hj0]
      by_cases hj3 : j % 3 = 0
      · rw [if_pos hj3, if_pos hj3]
        norm_num
      · rw [if_neg hj3, if_neg hj3]
        norm_num
  have ha_eq : ∀ k, P3543442143562989776.a k =
      ∑ j ∈ Finset.range (k + 1), P3543442143562989776.f1 j := by
    intro k
    simp only [P3543442143562989776.a, SequenceMachineLib.memo_apply]
  have hformula : ∀ n, (A047217 (n + 1) : ℚ) =
      (n : ℚ) + 2 * (⌊(n : ℚ) / 3⌋ : ℚ) := by
    intro n
    simp only [A047217, P5680528817059073200.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    push_cast <;> ring
  have hfloor : ∀ m, (A047217 (m + 3 + 1) : ℚ) =
      (A047217 (m + 1) : ℚ) + 5 := by
    intro m
    rw [hformula (m + 3), hformula m]
    have heq : (((m + 3 : ℕ) : ℚ) / 3) = ((m : ℚ) / 3) + 1 := by
      push_cast
      ring
    rw [heq, Int.floor_add_one]
    push_cast <;> ring
  have hsum_step : ∀ m, P3543442143562989776.a (m + 3) =
      P3543442143562989776.a m + 5 := by
    intro m
    have hne1 : m + 1 ≠ 0 := by omega
    have hne2 : m + 2 ≠ 0 := by omega
    have hne3 : m + 3 ≠ 0 := by omega
    have htriple : P3543442143562989776.f1 (m + 1) +
        P3543442143562989776.f1 (m + 2) +
        P3543442143562989776.f1 (m + 3) = 5 := by
      have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
        have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
        omega
      rcases hm with h | h | h
      · have h1 : (m + 1) % 3 = 1 := by omega
        have h2 : (m + 2) % 3 = 2 := by omega
        have h3 : (m + 3) % 3 = 0 := by omega
        simp [hf1 (m + 1), hf1 (m + 2), hf1 (m + 3), h1, h2, h3,
          hne1, hne2, hne3] <;> norm_num
      · have h1 : (m + 1) % 3 = 2 := by omega
        have h2 : (m + 2) % 3 = 0 := by omega
        have h3 : (m + 3) % 3 = 1 := by omega
        simp [hf1 (m + 1), hf1 (m + 2), hf1 (m + 3), h1, h2, h3,
          hne1, hne2, hne3] <;> norm_num
      · have h1 : (m + 1) % 3 = 0 := by omega
        have h2 : (m + 2) % 3 = 1 := by omega
        have h3 : (m + 3) % 3 = 2 := by omega
        simp [hf1 (m + 1), hf1 (m + 2), hf1 (m + 3), h1, h2, h3,
          hne1, hne2, hne3] <;> norm_num
    rw [ha_eq (m + 3), ha_eq m, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [htriple]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 3
    · interval_cases n <;>
        simp [ha_eq, hf1, A047217, P5680528817059073200.a,
          Finset.sum_range_succ] <;>
        norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have ihm := ih m (by omega)
      rw [hsum_step m, hfloor m, ihm]
