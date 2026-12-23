import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((x+x^2+x^3+2x^4+x^5)/(1-x-x^5+x^6))` -/
theorem A047256.P16931847871902158918.correct : A047256.P16931847871902158918.Spec := by
  have hfloor : ∀ n : ℕ, ⌊((n : ℚ) + 1) / 5⌋ = (((n + 1) / 5 : ℕ) : ℤ) := by
    intro n
    have h1 : 5 * ((n + 1) / 5) ≤ n + 1 := by omega
    have h2 : n + 1 < 5 * ((n + 1) / 5 + 1) := by omega
    rw [Int.floor_eq_iff]
    have e : (((((n + 1) / 5 : ℕ) : ℤ) : ℚ)) = (((n + 1) / 5 : ℕ) : ℚ) := by norm_cast
    constructor
    · rw [e]
      have h1q : (((5 * ((n + 1) / 5) : ℕ) : ℚ)) ≤ (((n + 1 : ℕ) : ℚ)) := by exact_mod_cast h1
      push_cast at h1q
      linarith
    · rw [e]
      have h2q : (((n + 1 : ℕ) : ℚ)) < (((5 * ((n + 1) / 5 + 1) : ℕ) : ℚ)) := by exact_mod_cast h2
      push_cast at h2q
      linarith
  have hR : ∀ n : ℕ, A047256 (n + 1) = (n : ℤ) + (((n + 1) / 5 : ℕ) : ℤ) := by
    intro n
    have h1 : A047256 (n + 1) = A047256.P10615447941484584023.a n := rfl
    rw [h1]
    unfold A047256.P10615447941484584023.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hfloor n]
    ring
  have hL0 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hL1 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0]
  have hL2 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1]
  have hL3 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2]
  have hL4 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2, hL3]
  have hL5 : SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2, hL3, hL4]
  have hLrec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n =
      SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
        SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
        SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have hlen1 : ([0, 1, 1, 1, 2, 1] : List ℤ).length ≤ n := by
      show 6 ≤ n
      omega
    have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 7 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hMain : ∀ n, SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n =
      (n : ℤ) + (((n + 1) / 5 : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn6 : 6 ≤ n
    · rw [hLrec n hn6, IH (n - 1) (by omega), IH (n - 5) (by omega), IH (n - 6) (by omega)]
      omega
    · have hn : n ≤ 5 := by omega
      interval_cases n <;> simp [hL0, hL1, hL2, hL3, hL4, hL5] <;> norm_num
  show ∀ n, P16931847871902158918.a n = A047256 (n + 1)
  intro n
  rw [hR n]
  exact hMain n
