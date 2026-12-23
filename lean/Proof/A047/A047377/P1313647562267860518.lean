import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((x+3x^2+x^3+2x^4)/(1-x-x^4+x^5))` -/
theorem A047377.P1313647562267860518.correct : A047377.P1313647562267860518.Spec := by
  show ∀ n, P1313647562267860518.a n = A047377 (n + 1)
  have hf : ∀ m : ℕ, ⌊(m : ℚ) / 2⌋ = (m : ℤ) / 2 := by
    intro m
    rw [Int.floor_eq_iff]
    have h1 : 2 * ((m : ℤ) / 2) ≤ (m : ℤ) := by omega
    have h2 : (m : ℤ) < 2 * ((m : ℤ) / 2) + 2 := by omega
    have h1q : (((2 * ((m : ℤ) / 2) : ℤ)) : ℚ) ≤ (((m : ℤ)) : ℚ) := by exact_mod_cast h1
    have h2q : (((m : ℤ)) : ℚ) < (((2 * ((m : ℤ) / 2) + 2 : ℤ)) : ℚ) := by exact_mod_cast h2
    push_cast at h1q h2q
    push_cast
    constructor <;> linarith
  have hf2 : ∀ m : ℕ, ⌊((m : ℤ) - 2 : ℚ) / 4⌋ = ((m : ℤ) - 2) / 4 := by
    intro m
    rw [Int.floor_eq_iff]
    have h1 : 4 * (((m : ℤ) - 2) / 4) ≤ (m : ℤ) - 2 := by omega
    have h2 : (m : ℤ) - 2 < 4 * (((m : ℤ) - 2) / 4) + 4 := by omega
    have h1q : (((4 * (((m : ℤ) - 2) / 4) : ℤ)) : ℚ) ≤ ((((m : ℤ) - 2 : ℤ)) : ℚ) := by exact_mod_cast h1
    have h2q : ((((m : ℤ) - 2 : ℤ)) : ℚ) < (((4 * (((m : ℤ) - 2) / 4) + 4 : ℤ)) : ℚ) := by exact_mod_cast h2
    push_cast at h1q h2q
    push_cast
    constructor <;> linarith
  have hL0 : SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hL1 : SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_one, hL0]
    show (1 : ℤ) - (-1 : ℤ) * 0 = 1
    norm_num
  have hL2 : SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1]
  have hL3 : SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2]
  have hL4 : SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] 4 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2, hL3]
  have hMain : ∀ n, SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] n = A047377 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp only [hL0, hL1, hL2, hL3, hL4] <;> unfold A047377 A047377.P13747638712742402340.a <;> simp only [SequenceMachineLib.memo_apply] <;> norm_num
      · have hn5 : 5 ≤ n := by omega
        have hbrec : SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] (n - 4) - SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] (n - 5) := by
          have hlen1 : ([0, 1, 3, 1, 2] : List ℤ).length ≤ n := by
            show 5 ≤ n
            omega
          have hlen2 : ([1, -1, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
            show 6 ≤ n + 1
            omega
          have h := SequenceMachineLib.ogf_eq_lags [0, 1, 3, 1, 2] [1, -1, 0, 0, -1, 1] n hlen1 hlen2
          rw [h]
          simp [Finset.sum_range_succ] <;> ring
        have hCrec : A047377 (n + 1) = A047377 (n - 1 + 1) + A047377 (n - 4 + 1) - A047377 (n - 5 + 1) := by
          unfold A047377 A047377.P13747638712742402340.a
          simp only [SequenceMachineLib.memo_apply]
          have e1 : n + 1 - 1 = n := by omega
          have e2 : n - 1 + 1 - 1 = n - 1 := by omega
          have e3 : n - 4 + 1 - 1 = n - 4 := by omega
          have e4 : n - 5 + 1 - 1 = n - 5 := by omega
          rw [e1, e2, e3, e4]
          simp only [hf, hf2]
          omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        rw [hbrec, ih1, ih4, ih5, hCrec]
  intro n
  exact hMain n
