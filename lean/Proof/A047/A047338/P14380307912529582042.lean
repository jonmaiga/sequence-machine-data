import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[A164117(n)²]` -/
theorem A047338.P14380307912529582042.correct : A047338.P14380307912529582042.Spec := by
  intro n
  have hdef : ∀ k, A164117 k = SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] k := by
    intro k
    simp [A164117, A164117.P13940159785774736757.a]
  have b0 : A164117 0 = 1 := by
    rw [hdef 0, SequenceMachineLib.ogf_zero]
    simp <;> decide
  have b1 : A164117 1 = -1 := by
    rw [hdef 1, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ] <;> decide
  have b2 : A164117 2 = 1 := by
    rw [hdef 2, SequenceMachineLib.ogf_apply]
    simp [← hdef, Finset.sum_range_succ, b0, b1] <;> decide
  have b3 : A164117 3 = -1 := by
    rw [hdef 3, SequenceMachineLib.ogf_apply]
    simp [← hdef, Finset.sum_range_succ, b0, b1, b2] <;> decide
  have b4 : A164117 4 = 2 := by
    rw [hdef 4, SequenceMachineLib.ogf_apply]
    simp [← hdef, Finset.sum_range_succ, b0, b1, b2, b3] <;> decide
  have b5 : A164117 5 = -1 := by
    rw [hdef 5, SequenceMachineLib.ogf_apply]
    simp [← hdef, Finset.sum_range_succ, b0, b1, b2, b3, b4] <;> decide
  have b6 : A164117 6 = 1 := by
    rw [hdef 6, SequenceMachineLib.ogf_apply]
    simp [← hdef, Finset.sum_range_succ, b0, b1, b2, b3, b4, b5] <;> decide
  have b7 : A164117 7 = -1 := by
    rw [hdef 7, SequenceMachineLib.ogf_apply]
    simp [← hdef, Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6] <;> decide
  have b8 : A164117 8 = 2 := by
    rw [hdef 8, SequenceMachineLib.ogf_apply]
    simp [← hdef, Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7] <;> decide
  have b9 : A164117 9 = -1 := by
    rw [hdef 9, SequenceMachineLib.ogf_apply]
    simp [← hdef, Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7, b8] <;> decide
  have b10 : A164117 10 = 1 := by
    rw [hdef 10, SequenceMachineLib.ogf_apply]
    simp [← hdef, Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] <;> decide
  have b11 : A164117 11 = -1 := by
    rw [hdef 11, SequenceMachineLib.ogf_apply]
    simp [← hdef, Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] <;> decide
  have hA : ∀ k : ℕ, A164117 k = if k = 0 then (1 : ℤ) else if k % 4 = 0 then 2 else if k % 4 = 2 then 1 else -1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k IH =>
      by_cases hk : k < 12
      · interval_cases k <;> simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
      · have hk12 : 12 ≤ k := by omega
        have h2 : A164117 (k - 2) = if k % 4 = 2 then (2 : ℤ) else if k % 4 = 0 then 1 else -1 := by
          rw [IH (k - 2) (by omega)]
          split_ifs <;> omega
        have h4 : A164117 (k - 4) = if k % 4 = 0 then (2 : ℤ) else if k % 4 = 2 then 1 else -1 := by
          rw [IH (k - 4) (by omega)]
          split_ifs <;> omega
        have h5 : A164117 (k - 5) = if k % 4 = 1 then (2 : ℤ) else if k % 4 = 3 then 1 else -1 := by
          rw [IH (k - 5) (by omega)]
          split_ifs <;> omega
        have h6 : A164117 (k - 6) = if k % 4 = 2 then (2 : ℤ) else if k % 4 = 0 then 1 else -1 := by
          rw [IH (k - 6) (by omega)]
          split_ifs <;> omega
        have h7 : A164117 (k - 7) = if k % 4 = 3 then (2 : ℤ) else if k % 4 = 1 then 1 else -1 := by
          rw [IH (k - 7) (by omega)]
          split_ifs <;> omega
        have h9 : A164117 (k - 9) = if k % 4 = 1 then (2 : ℤ) else if k % 4 = 3 then 1 else -1 := by
          rw [IH (k - 9) (by omega)]
          split_ifs <;> omega
        have h11 : A164117 (k - 11) = if k % 4 = 3 then (2 : ℤ) else if k % 4 = 1 then 1 else -1 := by
          rw [IH (k - 11) (by omega)]
          split_ifs <;> omega
        have hrec := SequenceMachineLib.ogf_eq_lags [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] k hk12 (Nat.le_succ_of_le hk12)
        simp only [← hdef] at hrec
        rw [hrec]
        simp [Finset.sum_range_succ]
        rw [h2, h4, h5, h6, h7, h9, h11]
        have hk0 : k ≠ 0 := by omega
        rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;> simp [h, hk0] <;> decide
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 4⌋ = ((k / 4 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have h1 : k / 4 * 4 ≤ k := by omega
    have h2 : k < (k / 4 + 1) * 4 := by omega
    have h1q : ((k / 4 : ℕ) : ℚ) * 4 ≤ (k : ℚ) := by exact_mod_cast h1
    have h2q : (k : ℚ) < (((k / 4 : ℕ) : ℚ) + 1) * 4 := by exact_mod_cast h2
    constructor <;> linarith
  have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), (A164117 j) ^ 2) = (k : ℤ) + 1 + 3 * ((k / 4 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => simp [hA 0]
    | succ k IH =>
      rw [Finset.sum_range_succ, IH, hA (k + 1)]
      have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hcases with h | h | h | h
      · have e1 : (k + 1) % 4 = 1 := by omega
        have e2 : (k + 1) / 4 = k / 4 := by omega
        simp [e1, e2] <;> push_cast <;> ring
      · have e1 : (k + 1) % 4 = 2 := by omega
        have e2 : (k + 1) / 4 = k / 4 := by omega
        simp [e1, e2] <;> push_cast <;> ring
      · have e1 : (k + 1) % 4 = 3 := by omega
        have e2 : (k + 1) / 4 = k / 4 := by omega
        simp [e1, e2] <;> push_cast <;> ring
      · have e1 : (k + 1) % 4 = 0 := by omega
        have e2 : (k + 1) / 4 = k / 4 + 1 := by omega
        simp [e1, e2] <;> push_cast <;> ring
  simp only [P14380307912529582042.a, P14380307912529582042.f1, SequenceMachineLib.memo_apply, A047338, A047338.P6849355561173755493.a, Nat.add_sub_cancel]
  rw [hsum n, hfloor n]
