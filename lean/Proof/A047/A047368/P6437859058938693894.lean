import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n+1-(n+1)/7]` -/
theorem A047368.P6437859058938693894.correct : A047368.P6437859058938693894.Spec := by
  intro n
  set K : ℕ := ⌊7 * (n : ℚ) / 6⌋.toNat with hK
  have hfloor_nonneg : 0 ≤ ⌊7 * (n : ℚ) / 6⌋ := by
    rw [Int.floor_nonneg]
    positivity
  have hK_int : (K : ℤ) = ⌊7 * (n : ℚ) / 6⌋ := by
    rw [hK]
    exact Int.toNat_of_nonneg hfloor_nonneg
  have hK_rat : (K : ℚ) = (⌊7 * (n : ℚ) / 6⌋ : ℚ) := by
    exact_mod_cast hK_int
  have hle : (K : ℚ) ≤ 7 * (n : ℚ) / 6 := by
    rw [hK_rat]
    exact Int.floor_le _
  have hlt_floor : 7 * (n : ℚ) / 6 < (K : ℚ) + 1 := by
    rw [hK_rat]
    exact Int.lt_floor_add_one _
  have hpK : (n : ℚ) < (K : ℚ) + 1 - ((K : ℚ) + 1) / 7 := by linarith
  have hnot : ∀ j < K, ¬ (n : ℚ) < (j : ℚ) + 1 - ((j : ℚ) + 1) / 7 := by
    intro j hj
    have hj1 : (j : ℚ) + 1 ≤ (K : ℚ) := by
      have hnat : j + 1 ≤ K := hj
      exact_mod_cast hnat
    linarith
  have hcount : Nat.count (fun j => (n : ℚ) < (j : ℚ) + 1 - ((j : ℚ) + 1) / 7) K = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [Finset.mem_range] at hx
    exact hnot x hx
  have hnth : SequenceMachineLib.nth (fun j => (n : ℚ) < P6437859058938693894.f1 j) 0 = K := by
    rw [SequenceMachineLib.nth_eq]
    show Nat.nth (fun j => (n : ℚ) < (j : ℚ) + 1 - ((j : ℚ) + 1) / 7) 0 = K
    rw [← hcount]
    exact Nat.nth_count hpK
  have ha : P6437859058938693894.a n = K := by
    show SequenceMachineLib.nth (fun j => (n : ℚ) < P6437859058938693894.f1 j) 0 = K
    exact hnth
  rw [ha]
  simp only [A047368, A047368.P644137771034393929.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact hK_int
