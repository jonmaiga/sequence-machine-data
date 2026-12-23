import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((1+2x+x^2+2x^3+x^4)/(1-x-x^4+x^5))` -/
theorem A047298.P12146243717172291915.correct : A047298.P12146243717172291915.Spec := by
  have hL0 : SequenceMachineLib.ogf [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero]
  have hL1 : SequenceMachineLib.ogf [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_one, hL0]
    show (2 : ℤ) - (-1 : ℤ) * 1 = 3
    norm_num
  have hL2 : SequenceMachineLib.ogf [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, hL0, hL1]
    show (1 : ℤ) - (0 + 0 * 1 + (-1 : ℤ) * 3) = 4
    norm_num
  have hL3 : SequenceMachineLib.ogf [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] 3 = 6 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, hL0, hL1, hL2]
    show (2 : ℤ) - (0 + 0 * 1 + 0 * 3 + (-1 : ℤ) * 4) = 6
    norm_num
  have hL4 : SequenceMachineLib.ogf [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] 4 = 8 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hL0, hL1, hL2, hL3]
    show (1 : ℤ) - (0 + (-1 : ℤ) * 1 + 0 * 3 + 0 * 4 + (-1 : ℤ) * 6) = 8
    norm_num
  have hLrec : ∀ n, 5 ≤ n → SequenceMachineLib.ogf [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] n =
      SequenceMachineLib.ogf [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] (n - 1) +
      SequenceMachineLib.ogf [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] (n - 4) -
      SequenceMachineLib.ogf [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] (n - 5) := by
    intro n hn
    have hlen1 : ([1, 2, 1, 2, 1] : List ℤ).length ≤ n := by
      show 5 ≤ n
      omega
    have hlen2 : ([1, -1, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 6 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] n hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hB4 : ∀ m : ℕ, ⌈(⌈(7 * ((m + 4 : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2⌉ =
      ⌈(⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2⌉ + 7 := by
    intro m
    have hi := Int.ceil_eq_iff.mp (rfl : ⌈(7 * (m : ℚ) + 2) / 2⌉ = ⌈(7 * (m : ℚ) + 2) / 2⌉)
    have ho := Int.ceil_eq_iff.mp (rfl : ⌈(⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2⌉ =
      ⌈(⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2⌉)
    have hinner : ⌈(7 * ((m + 4 : ℕ) : ℚ) + 2) / 2⌉ = ⌈(7 * (m : ℚ) + 2) / 2⌉ + 14 := by
      rw [Int.ceil_eq_iff]
      constructor
      · push_cast
        linarith [hi.1, hi.2]
      · push_cast
        linarith [hi.1, hi.2]
    rw [hinner, Int.ceil_eq_iff]
    constructor
    · push_cast
      linarith [ho.1, ho.2]
    · push_cast
      linarith [ho.1, ho.2]
  have hMain : ∀ n, SequenceMachineLib.ogf [1, 2, 1, 2, 1] [1, -1, 0, 0, -1, 1] n =
      ⌈(⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) / 2⌉ := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn : n < 5
    · interval_cases n
      · rw [hL0]
        norm_num
      · rw [hL1]
        norm_num
      · rw [hL2]
        norm_num
      · rw [hL3]
        norm_num
      · rw [hL4]
        norm_num
    · push_neg at hn
      have hrec := hLrec n hn
      rw [hrec, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
      have e1 := hB4 (n - 4)
      have e2 := hB4 (n - 5)
      rw [show n - 4 + 4 = n by omega] at e1
      rw [show n - 5 + 4 = n - 1 by omega] at e2
      rw [e2, e1]
      ring
  show ∀ n, P12146243717172291915.a n = A047298 (n + 1)
  intro n
  exact hMain n
