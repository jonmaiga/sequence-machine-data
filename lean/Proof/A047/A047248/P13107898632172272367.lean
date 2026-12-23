import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(6/5*n)` -/
theorem A047248.P13107898632172272367.correct : A047248.P13107898632172272367.Spec := by
  intro n
  have key : ∀ n : ℕ, SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
      ⌈(6 : ℚ) / 5 * (n : ℚ)⌉ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · have hc0 : ⌈(6 : ℚ) / 5 * ((0 : ℕ) : ℚ)⌉ = 0 := by
          rw [Int.ceil_eq_iff]
          norm_num
        have hc1 : ⌈(6 : ℚ) / 5 * ((1 : ℕ) : ℚ)⌉ = 2 := by
          rw [Int.ceil_eq_iff]
          norm_num
        have hc2 : ⌈(6 : ℚ) / 5 * ((2 : ℕ) : ℚ)⌉ = 3 := by
          rw [Int.ceil_eq_iff]
          norm_num
        have hc3 : ⌈(6 : ℚ) / 5 * ((3 : ℕ) : ℚ)⌉ = 4 := by
          rw [Int.ceil_eq_iff]
          norm_num
        have hc4 : ⌈(6 : ℚ) / 5 * ((4 : ℕ) : ℚ)⌉ = 5 := by
          rw [Int.ceil_eq_iff]
          norm_num
        have hc5 : ⌈(6 : ℚ) / 5 * ((5 : ℕ) : ℚ)⌉ = 6 := by
          rw [Int.ceil_eq_iff]
          norm_num
        interval_cases n
        · rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_zero]
          rw [hc0]
          decide
        · rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero]
          rw [ih 0 (by omega), hc0, hc1]
          decide
        · rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero]
          rw [ih 0 (by omega), ih 1 (by omega), hc0, hc1, hc2]
          decide
        · rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero]
          rw [ih 0 (by omega), ih 1 (by omega), ih 2 (by omega), hc0, hc1, hc2, hc3]
          decide
        · rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero]
          rw [ih 0 (by omega), ih 1 (by omega), ih 2 (by omega), ih 3 (by omega), hc0, hc1, hc2, hc3, hc4]
          decide
        · rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero]
          rw [ih 0 (by omega), ih 1 (by omega), ih 2 (by omega), ih 3 (by omega), ih 4 (by omega), hc0, hc1, hc2, hc3, hc4, hc5]
          decide
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
        have shift : ∀ (x : ℚ) (z : ℤ), ⌈x + (z : ℚ)⌉ = ⌈x⌉ + z := by
          intro x z
          rw [Int.ceil_eq_iff]
          have h := Int.ceil_eq_iff.mp (rfl : ⌈x⌉ = ⌈x⌉)
          push_cast
          refine ⟨?_, ?_⟩ <;> linarith [h.1, h.2]
        have hlag := SequenceMachineLib.ogf_eq_lags [0, 2, 1, 1, 1, 1]
          [1, -1, 0, 0, 0, -1, 1] (m + 6)
          (by
            have h : ([0, 2, 1, 1, 1, 1] : List ℤ).length = 6 := rfl
            omega)
          (by
            have h : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
            omega)
        rw [show ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 6 from rfl] at hlag
        have hsum : (∑ j ∈ Finset.range 6,
            ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (j + 1) 0 *
              SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m + 6 - (j + 1))) =
            - SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m + 5) -
              SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m + 1) +
              SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m := by
          simp [Finset.sum_range_succ,
            show m + 6 - 1 = m + 5 by omega,
            show m + 6 - 5 = m + 1 by omega,
            show m + 6 - 6 = m by omega,
            show ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 by decide,
            show ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 by decide,
            show ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 by decide,
            show ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 by decide,
            show ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 by decide,
            show ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 by decide] <;> ring
        rw [hsum] at hlag
        rw [hlag, ih (m + 5) (by omega), ih (m + 1) (by omega), ih m (by omega)]
        have hc1 : ⌈(6 : ℚ) / 5 * ((m + 6 : ℕ) : ℚ)⌉ =
            ⌈(6 : ℚ) / 5 * ((m + 1 : ℕ) : ℚ)⌉ + 6 := by
          have heq : (6 : ℚ) / 5 * ((m + 6 : ℕ) : ℚ) =
              (6 : ℚ) / 5 * ((m + 1 : ℕ) : ℚ) + ((6 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [heq, shift]
        have hc2 : ⌈(6 : ℚ) / 5 * ((m + 5 : ℕ) : ℚ)⌉ =
            ⌈(6 : ℚ) / 5 * ((m : ℕ) : ℚ)⌉ + 6 := by
          have heq : (6 : ℚ) / 5 * ((m + 5 : ℕ) : ℚ) =
              (6 : ℚ) / 5 * ((m : ℕ) : ℚ) + ((6 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [heq, shift]
        rw [hc1, hc2]
        omega
  show ⌈(6 : ℚ) / 5 * (n : ℚ)⌉ =
    SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n
  exact (key n).symm
