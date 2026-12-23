import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((2x+2x^2+2x^3+x^4)/(1-x-x^4+x^5))` -/
theorem A047293.P12838914163105803055.correct : A047293.P12838914163105803055.Spec := by
  have hL0 : SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hL1 : SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_one, hL0]
    show (2 : ℤ) - (-1 : ℤ) * 0 = 2
    norm_num
  have hL2 : SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_succ, Finset.sum_range_one, hL0, hL1]
    show (2 : ℤ) - ((0 : ℤ) * 0 + (-1 : ℤ) * 2) = 4
    norm_num
  have hL3 : SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] 3 = 6 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hL0, hL1, hL2]
    show (2 : ℤ) - (((0 : ℤ) * 0 + (0 : ℤ) * 2) + (-1 : ℤ) * 4) = 6
    norm_num
  have hL4 : SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] 4 = 7 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hL0, hL1, hL2, hL3]
    show (1 : ℤ) - ((((-1 : ℤ) * 0 + (0 : ℤ) * 2) + (0 : ℤ) * 4) + (-1 : ℤ) * 6) = 7
    norm_num
  have hLrec : ∀ n, 5 ≤ n → SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] (n - 4) - SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] (n - 5) := by
    intro n hn
    have hlen1 : ([0, 2, 2, 2, 1] : List ℤ).length ≤ n := by
      show 5 ≤ n
      omega
    have hlen2 : ([1, -1, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 6 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] n hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hceil : ∀ a : ℚ, ⌈a + ((14 : ℤ) : ℚ)⌉ = ⌈a⌉ + 14 := by
    intro a
    apply le_antisymm
    · rw [Int.ceil_le]
      push_cast
      have h := Int.le_ceil a
      linarith
    · by_contra hc
      have hc' := lt_of_not_ge hc
      have hle13 : ⌈a + ((14 : ℤ) : ℚ)⌉ ≤ ⌈a⌉ + 13 := by omega
      have hcQ : ((⌈a + ((14 : ℤ) : ℚ)⌉ : ℤ) : ℚ) ≤ ((⌈a⌉ + 13 : ℤ) : ℚ) := by
        exact_mod_cast hle13
      push_cast at hcQ
      have h1 : a + ((14 : ℤ) : ℚ) ≤ ((⌈a + ((14 : ℤ) : ℚ)⌉ : ℤ) : ℚ) := Int.le_ceil _
      push_cast at h1
      have h2 : ((⌈a⌉ : ℤ) : ℚ) < a + 1 := Int.ceil_lt_add_one a
      linarith
  have hT4 : ∀ m : ℕ, A047293 (m + 4 + 1) = A047293 (m + 1) + 7 := by
    intro m
    unfold A047293 A047293.P14738419033984554259.a
    simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    push_cast
    have earg : (7 * ((m : ℚ) + 4) + 2) / 2 = (7 * (m : ℚ) + 2) / 2 + ((14 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [earg, hceil]
    have efloor : (((⌈(7 * (m : ℚ) + 2) / 2⌉ + 14 : ℤ) : ℚ) / 2) = ((⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2) + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [efloor, Int.floor_add_intCast]
  have hB0 : A047293 (0 + 1) = 0 := by
    unfold A047293 A047293.P14738419033984554259.a
    simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    norm_num
  have hB1 : A047293 (1 + 1) = 2 := by
    unfold A047293 A047293.P14738419033984554259.a
    simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    norm_num
  have hB2 : A047293 (2 + 1) = 4 := by
    unfold A047293 A047293.P14738419033984554259.a
    simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    norm_num
  have hB3 : A047293 (3 + 1) = 6 := by
    unfold A047293 A047293.P14738419033984554259.a
    simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    norm_num
  have hB4 : A047293 (4 + 1) = 7 := by
    unfold A047293 A047293.P14738419033984554259.a
    simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    norm_num
  have hMain : ∀ n, SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -1, 0, 0, -1, 1] n = A047293 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on
    next n ih =>
      by_cases hn : n < 5
      · interval_cases n
        · rw [hL0, hB0]
        · rw [hL1, hB1]
        · rw [hL2, hB2]
        · rw [hL3, hB3]
        · rw [hL4, hB4]
      · have hn5 : 5 ≤ n := by omega
        rw [hLrec n hn5, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
        have e1 : A047293 (n - 1 + 1) = A047293 (n - 5 + 1) + 7 := by
          have h := hT4 (n - 5)
          have he : n - 5 + 4 + 1 = n - 1 + 1 := by omega
          rw [he] at h
          exact h
        have e2 : A047293 (n + 1) = A047293 (n - 4 + 1) + 7 := by
          have h := hT4 (n - 4)
          have he : n - 4 + 4 + 1 = n + 1 := by omega
          rw [he] at h
          exact h
        rw [e1, e2]
        ring
  show ∀ n, P12838914163105803055.a n = A047293 (n + 1)
  intro n
  exact hMain n
