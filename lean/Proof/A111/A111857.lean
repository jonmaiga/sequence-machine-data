import Prog.A111.A1118
import Mathlib.Tactic

open SequenceMachineLib

private theorem valuation_ten (x : ℕ) (h3 : 3 ≤ x) (h12 : x ≤ 12) :
    valuation x 10 = if x = 10 then 1 else 0 := by
  interval_cases x <;> simp [valuation]

/-- The summand of the program is 1 at the numbers with the digit 7, otherwise 0. -/
private theorem summand_eq (j : ℕ) :
    A111857.P18297356022564495943.f1 j = if ⌊10 * Real.sqrt ((j + 1 : ℕ) : ℝ)⌋ % 10 = 7 then 1 else 0 := by
  simp only [A111857.P18297356022564495943.f1, memo_apply]
  push_cast
  have h0 : 0 ≤ ⌊10 * Real.sqrt ((j : ℝ) + 1)⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [Int.tmod_eq_emod_of_nonneg h0]
  have h1 := Int.emod_nonneg ⌊10 * Real.sqrt ((j : ℝ) + 1)⌋ (by norm_num : (10 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos ⌊10 * Real.sqrt ((j : ℝ) + 1)⌋ (by norm_num : (0 : ℤ) < 10)
  generalize ⌊10 * Real.sqrt ((j : ℝ) + 1)⌋ % 10 = d at h1 h2 ⊢
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have he : e < 10 := by exact_mod_cast h2
  have h3 : ((e : ℤ) + 3).toNat = e + 3 := by omega
  rw [h3, valuation_ten (e + 3) (by omega) (by omega)]
  have h4 : ((e : ℤ) = 7) ↔ e + 3 = 10 := by omega
  simp only [h4]

/-- A111857 counts the numbers m from 1 to n whose square root has 7 as its first digit after the point. The
count starts at 0, which does not have the digit. -/
theorem A111857.anchor (n : ℕ) (hn : 1 ≤ n) :
    A111857 n = (Nat.count (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7) (n + 1) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : ¬ (⌊10 * Real.sqrt ((0 : ℕ) : ℝ)⌋ % 10 = 7) := by simp
  simp only [A111857, A111857.P18297356022564495943.a, memo_apply, Nat.add_sub_cancel]
  rw [Nat.count_succ']
  simp only [h0, ↓reduceIte, add_zero]
  rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  exact_mod_cast Finset.sum_congr rfl (fun i _ => summand_eq i)
