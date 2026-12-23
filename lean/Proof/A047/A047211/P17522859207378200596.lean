import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((2+2x+x^2)/(1-x-x^2+x^3))` -/
theorem A047211.P17522859207378200596.correct : A047211.P17522859207378200596.Spec := by
  have hr_even : ∀ k : ℕ, A047211 (2 * k + 1) = 5 * (k : ℤ) + 2 := by
    intro k
    show A047211.P10684365419196022645.a (2 * k) = 5 * (k : ℤ) + 2
    unfold A047211.P10684365419196022645.a
    simp only [SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hr_odd : ∀ k : ℕ, A047211 (2 * k + 2) = 5 * (k : ℤ) + 4 := by
    intro k
    show A047211.P10684365419196022645.a (2 * k + 1) = 5 * (k : ℤ) + 4
    unfold A047211.P10684365419196022645.a
    simp only [SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hR0 : A047211 (0 + 1) = 2 := by
    rw [show 0 + 1 = 2 * 0 + 1 by norm_num, hr_even 0]
    norm_num
  have hR1 : A047211 (1 + 1) = 4 := by
    rw [show 1 + 1 = 2 * 0 + 2 by norm_num, hr_odd 0]
    norm_num
  have hR2 : A047211 (2 + 1) = 7 := by
    rw [show 2 + 1 = 2 * 1 + 1 by norm_num, hr_even 1]
    norm_num
  have hRrec : ∀ n, 3 ≤ n → A047211 (n + 1) = A047211 ((n - 1) + 1) + A047211 ((n - 2) + 1) - A047211 ((n - 3) + 1) := by
    intro n hn
    obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    · have hk2 : 2 ≤ k := by omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk2
      have e1 : 2 * (2 + m) - 1 + 1 = 2 * (m + 1) + 2 := by omega
      have e2 : 2 * (2 + m) - 2 + 1 = 2 * (m + 1) + 1 := by omega
      have e3 : 2 * (2 + m) - 3 + 1 = 2 * m + 2 := by omega
      rw [e1, e2, e3, hr_even (2 + m), hr_odd (m + 1), hr_even (m + 1), hr_odd m]
      push_cast
      ring
    · have hk1 : 1 ≤ k := by omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
      have e0 : 2 * (1 + m) + 1 + 1 = 2 * (m + 1) + 2 := by omega
      have e1 : 2 * (1 + m) + 1 - 1 + 1 = 2 * (m + 1) + 1 := by omega
      have e2 : 2 * (1 + m) + 1 - 2 + 1 = 2 * m + 2 := by omega
      have e3 : 2 * (1 + m) + 1 - 3 + 1 = 2 * m + 1 := by omega
      rw [e0, e1, e2, e3, hr_odd (m + 1), hr_even (m + 1), hr_odd m, hr_even m]
      push_cast
      ring
  have hL0 : SequenceMachineLib.ogf [2, 2, 1] [1, -1, -1, 1] 0 = 2 := by
    simp [SequenceMachineLib.ogf_zero]
  have hL1 : SequenceMachineLib.ogf [2, 2, 1] [1, -1, -1, 1] 1 = 4 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_one, hL0]
    show (2 : ℤ) - (-1 : ℤ) * 2 = 4
    norm_num
  have hL2 : SequenceMachineLib.ogf [2, 2, 1] [1, -1, -1, 1] 2 = 7 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_succ, Finset.sum_range_one, hL0, hL1]
    show (1 : ℤ) - ((-1 : ℤ) * 2 + (-1 : ℤ) * 4) = 7
    norm_num
  have hLrec : ∀ n, 3 ≤ n → SequenceMachineLib.ogf [2, 2, 1] [1, -1, -1, 1] n = SequenceMachineLib.ogf [2, 2, 1] [1, -1, -1, 1] (n - 1) + SequenceMachineLib.ogf [2, 2, 1] [1, -1, -1, 1] (n - 2) - SequenceMachineLib.ogf [2, 2, 1] [1, -1, -1, 1] (n - 3) := by
    intro n hn
    have hlen1 : ([2, 2, 1] : List ℤ).length ≤ n := by
      show 3 ≤ n
      omega
    have hlen2 : ([1, -1, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 4 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [2, 2, 1] [1, -1, -1, 1] n hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hMain : ∀ n, SequenceMachineLib.ogf [2, 2, 1] [1, -1, -1, 1] n = A047211 (n + 1) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn0 : n = 0
    · subst hn0
      rw [hL0, hR0]
    · by_cases hn1 : n = 1
      · subst hn1
        rw [hL1, hR1]
      · by_cases hn2 : n = 2
        · subst hn2
          rw [hL2, hR2]
        · have hn3 : 3 ≤ n := by omega
          rw [hLrec n hn3, hRrec n hn3, IH (n - 1) (by omega), IH (n - 2) (by omega), IH (n - 3) (by omega)]
  show ∀ n, P17522859207378200596.a n = A047211 (n + 1)
  intro n
  exact hMain n
