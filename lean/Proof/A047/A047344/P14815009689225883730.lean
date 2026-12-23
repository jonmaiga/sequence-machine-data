import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(3/2*floor(n/2)+n)` -/
theorem A047344.P14815009689225883730.correct : A047344.P14815009689225883730.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [P14815009689225883730.a, A047344,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel] at ih ⊢
    by_cases hn : n < 5
    · interval_cases n <;>
        norm_num [P8669376299546858076.a, SequenceMachineLib.rec_of_lt] <;>
        simp [P8669376299546858076.a, SequenceMachineLib.rec_of_lt]
    · have hn5 : 5 ≤ n := by omega
      have hf0 : ∀ m : ℕ, ⌊(3 : ℚ) / 2 * (⌊((4 * m : ℕ) : ℚ) / 2⌋ : ℚ) +
          ((4 * m : ℕ) : ℚ)⌋ = 7 * (m : ℤ) := by
        intro m
        have hi : ⌊((4 * m : ℕ) : ℚ) / 2⌋ = 2 * (m : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        rw [hi, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hf1 : ∀ m : ℕ, ⌊(3 : ℚ) / 2 * (⌊((4 * m + 1 : ℕ) : ℚ) / 2⌋ : ℚ) +
          ((4 * m + 1 : ℕ) : ℚ)⌋ = 7 * (m : ℤ) + 1 := by
        intro m
        have hi : ⌊((4 * m + 1 : ℕ) : ℚ) / 2⌋ = 2 * (m : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        rw [hi, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hf2 : ∀ m : ℕ, ⌊(3 : ℚ) / 2 * (⌊((4 * m + 2 : ℕ) : ℚ) / 2⌋ : ℚ) +
          ((4 * m + 2 : ℕ) : ℚ)⌋ = 7 * (m : ℤ) + 3 := by
        intro m
        have hi : ⌊((4 * m + 2 : ℕ) : ℚ) / 2⌋ = 2 * (m : ℤ) + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        rw [hi, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hf3 : ∀ m : ℕ, ⌊(3 : ℚ) / 2 * (⌊((4 * m + 3 : ℕ) : ℚ) / 2⌋ : ℚ) +
          ((4 * m + 3 : ℕ) : ℚ)⌋ = 7 * (m : ℤ) + 4 := by
        intro m
        have hi : ⌊((4 * m + 3 : ℕ) : ℚ) / 2⌋ = 2 * (m : ℤ) + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        rw [hi, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hb : P8669376299546858076.a n =
          P8669376299546858076.a (n - 1) + P8669376299546858076.a (n - 4) -
            P8669376299546858076.a (n - 5) := by
        have hlen : ([0, 1, 3, 4, 7] : List ℤ).length ≤ n := by
          show 5 ≤ n
          omega
        have h1 : n - 1 < n := by omega
        have h2 : n - 4 < n := by omega
        have h3 : n - 5 < n := by omega
        simp only [P8669376299546858076.a]
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp [h1, h2, h3]
      rw [hb, ← ih (n - 1) (by omega), ← ih (n - 4) (by omega),
        ← ih (n - 5) (by omega)]
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · obtain ⟨m, hm⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
        rw [hm]
        have e1 : 4 * m - 1 = 4 * (m - 1) + 3 := by omega
        have e2 : 4 * m - 4 = 4 * (m - 1) := by omega
        have e3 : 4 * m - 5 = 4 * (m - 2) + 3 := by omega
        rw [e1, e2, e3, hf0 m, hf3 (m - 1), hf0 (m - 1), hf3 (m - 2)]
        omega
      · obtain ⟨m, hm⟩ : ∃ m, n = 4 * m + 1 := ⟨n / 4, by omega⟩
        rw [hm]
        have e1 : 4 * m + 1 - 1 = 4 * m := by omega
        have e2 : 4 * m + 1 - 4 = 4 * (m - 1) + 1 := by omega
        have e3 : 4 * m + 1 - 5 = 4 * (m - 1) := by omega
        rw [e1, e2, e3, hf1 m, hf0 m, hf1 (m - 1), hf0 (m - 1)]
        omega
      · obtain ⟨m, hm⟩ : ∃ m, n = 4 * m + 2 := ⟨n / 4, by omega⟩
        rw [hm]
        have e1 : 4 * m + 2 - 1 = 4 * m + 1 := by omega
        have e2 : 4 * m + 2 - 4 = 4 * (m - 1) + 2 := by omega
        have e3 : 4 * m + 2 - 5 = 4 * (m - 1) + 1 := by omega
        rw [e1, e2, e3, hf2 m, hf1 m, hf2 (m - 1), hf1 (m - 1)]
        omega
      · obtain ⟨m, hm⟩ : ∃ m, n = 4 * m + 3 := ⟨n / 4, by omega⟩
        rw [hm]
        have e1 : 4 * m + 3 - 1 = 4 * m + 2 := by omega
        have e2 : 4 * m + 3 - 4 = 4 * (m - 1) + 3 := by omega
        have e3 : 4 * m + 3 - 5 = 4 * (m - 1) + 2 := by omega
        rw [e1, e2, e3, hf3 m, hf2 m, hf3 (m - 1), hf2 (m - 1)]
        omega
