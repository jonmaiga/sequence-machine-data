import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((2+3x+2x^2)/(1-x-x^2+x^3))` -/
theorem A047385.P17153038841767365093.correct : A047385.P17153038841767365093.Spec := by
  have hL0 : SequenceMachineLib.ogf [2, 3, 2] [1, -1, -1, 1] 0 = 2 := by
    simp [SequenceMachineLib.ogf_zero]
  have hL1 : SequenceMachineLib.ogf [2, 3, 2] [1, -1, -1, 1] 1 = 5 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_one, hL0]
    show (3 : ℤ) - (-1 : ℤ) * 2 = 5
    norm_num
  have hL2 : SequenceMachineLib.ogf [2, 3, 2] [1, -1, -1, 1] 2 = 9 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_succ, Finset.sum_range_one, hL0, hL1]
    show (2 : ℤ) - ((-1 : ℤ) * 2 + (-1 : ℤ) * 5) = 9
    norm_num
  have hf : ∀ k : ℕ, ⌊((k : ℚ) + 1) / 2⌋ = (((k + 1) / 2 : ℕ) : ℤ) := by
    intro k
    have hle : 2 * ((k + 1) / 2) ≤ k + 1 := by omega
    have hlt : k + 1 < 2 * ((k + 1) / 2) + 2 := by omega
    have hleQ : (2 : ℚ) * (((k + 1) / 2 : ℕ) : ℚ) ≤ (k : ℚ) + 1 := by
      exact_mod_cast hle
    have hltQ : (k : ℚ) + 1 < (2 : ℚ) * (((k + 1) / 2 : ℕ) : ℚ) + 2 := by
      exact_mod_cast hlt
    have hcast : ((((k + 1) / 2 : ℕ) : ℤ) : ℚ) = (((k + 1) / 2 : ℕ) : ℚ) := by
      simp only [Int.cast_natCast]
    rw [Int.floor_eq_iff, hcast]
    constructor <;> linarith
  have hLrec : ∀ n, 3 ≤ n → SequenceMachineLib.ogf [2, 3, 2] [1, -1, -1, 1] n =
      SequenceMachineLib.ogf [2, 3, 2] [1, -1, -1, 1] (n - 1) +
      SequenceMachineLib.ogf [2, 3, 2] [1, -1, -1, 1] (n - 2) -
      SequenceMachineLib.ogf [2, 3, 2] [1, -1, -1, 1] (n - 3) := by
    intro n hn
    have hlen1 : ([2, 3, 2] : List ℤ).length ≤ n := hn
    have hlen2 : ([1, -1, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 4 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [2, 3, 2] [1, -1, -1, 1] n hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hMain : ∀ n : ℕ, SequenceMachineLib.ogf [2, 3, 2] [1, -1, -1, 1] n =
      4 * ((n : ℤ) + 1) - 2 - (((n + 1) / 2 : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn3 : n < 3
    · have hn012 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hn012 with rfl | rfl | rfl
      · rw [hL0]
        norm_num
      · rw [hL1]
        norm_num
      · rw [hL2]
        norm_num
    · have hn : 3 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih2 := ih (n - 2) (by omega)
      have ih3 := ih (n - 3) (by omega)
      rw [hLrec n hn, ih1, ih2, ih3]
      have e1 : n - 1 + 1 = n := by omega
      have e2 : n - 2 + 1 = n - 1 := by omega
      have e3 : n - 3 + 1 = n - 2 := by omega
      rw [e1, e2, e3]
      have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have c2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]
      rw [c1, c2, c3]
      omega
  intro n
  have h := hMain n
  unfold A047385 A047385.P5979542889575210673.a
  have esub : n + 1 - 1 = n := by omega
  simp only [SequenceMachineLib.memo_apply, esub]
  rw [hf n]
  exact h
