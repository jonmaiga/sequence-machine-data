import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((x+2x^2+3x^3)/(1-x-x^3+x^4))` -/
theorem A047242.P10605034653402978285.correct : A047242.P10605034653402978285.Spec := by
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    have h1 : ((m / 3 : ℕ) : ℚ) * 3 ≤ (m : ℚ) := by
      have h : m / 3 * 3 ≤ m := by omega
      exact_mod_cast h
    have h2 : (m : ℚ) < (((m / 3 : ℕ) : ℚ) + 1) * 3 := by
      have h : m < (m / 3 + 1) * 3 := by omega
      exact_mod_cast h
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hf2 : ∀ n : ℕ, ⌊((2 * (n + 1) : ℤ) - 2 : ℚ) / 3⌋ = (((2 * n) / 3 : ℕ) : ℤ) := by
    intro n
    have harg : ((2 * (n + 1) : ℤ) - 2 : ℚ) / 3 = ((2 * n : ℕ) : ℚ) / 3 := by
      push_cast
      ring
    rw [harg]
    exact hfloor (2 * n)
  have hf : ∀ n : ℕ, A047242 (n + 1) =
      (n : ℤ) + ((n / 3 : ℕ) : ℤ) + (((2 * n) / 3 : ℕ) : ℤ) := by
    intro n
    unfold A047242 A047242.P3888921886104642664.a
    simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hfloor n, hf2 n]
  have harith : ∀ n : ℕ, 4 ≤ n →
      (n : ℤ) + ((n / 3 : ℕ) : ℤ) + (((2 * n) / 3 : ℕ) : ℤ) =
      (((n - 1 : ℕ) : ℤ) + (((n - 1) / 3 : ℕ) : ℤ) + (((2 * (n - 1)) / 3 : ℕ) : ℤ)) +
      (((n - 3 : ℕ) : ℤ) + (((n - 3) / 3 : ℕ) : ℤ) + (((2 * (n - 3)) / 3 : ℕ) : ℤ)) -
      (((n - 4 : ℕ) : ℤ) + (((n - 4) / 3 : ℕ) : ℤ) + (((2 * (n - 4)) / 3 : ℕ) : ℤ)) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    have e4 : m + 4 - 4 = m := by omega
    rw [e1, e3, e4]
    have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
      have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
      omega
    rcases hcases with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
      rw [hk]
      omega
    · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
      rw [hk]
      omega
    · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
      rw [hk]
      omega
  have hL0 : SequenceMachineLib.ogf [0, 1, 2, 3] [1, -1, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hL1 : SequenceMachineLib.ogf [0, 1, 2, 3] [1, -1, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_one, hL0]
    show (1 : ℤ) - (-1 : ℤ) * 0 = 1
    norm_num
  have hL2 : SequenceMachineLib.ogf [0, 1, 2, 3] [1, -1, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1]
  have hL3 : SequenceMachineLib.ogf [0, 1, 2, 3] [1, -1, 0, -1, 1] 3 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2]
  have hLrec : ∀ n, 4 ≤ n →
      SequenceMachineLib.ogf [0, 1, 2, 3] [1, -1, 0, -1, 1] n =
      SequenceMachineLib.ogf [0, 1, 2, 3] [1, -1, 0, -1, 1] (n - 1) +
      SequenceMachineLib.ogf [0, 1, 2, 3] [1, -1, 0, -1, 1] (n - 3) -
      SequenceMachineLib.ogf [0, 1, 2, 3] [1, -1, 0, -1, 1] (n - 4) := by
    intro n hn
    have hlen1 : ([0, 1, 2, 3] : List ℤ).length ≤ n := by
      show 4 ≤ n
      exact hn
    have hlen2 : ([1, -1, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 5 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 2, 3] [1, -1, 0, -1, 1] n hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hMain : ∀ n, SequenceMachineLib.ogf [0, 1, 2, 3] [1, -1, 0, -1, 1] n =
      A047242 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hsmall : n < 4
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [hL0, hf 0]
        norm_num
      · rw [hL1, hf 1]
        norm_num
      · rw [hL2, hf 2]
        norm_num
      · rw [hL3, hf 3]
        norm_num
    · have hn : 4 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      rw [hLrec n hn, ih1, ih3, ih4, hf n, hf (n - 1), hf (n - 3), hf (n - 4)]
      exact (harith n hn).symm
  show ∀ n, P10605034653402978285.a n = A047242 (n + 1)
  intro n
  exact hMain n
