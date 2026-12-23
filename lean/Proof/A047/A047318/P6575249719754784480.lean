import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `n-floor((1-a(n-1))/7)` with `a(0)=0` -/
theorem A047318.P6575249719754784480.correct : A047318.P6575249719754784480.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 1
    · interval_cases n
      norm_num [P6575249719754784480.a, A047318, A047318.P2905461629642307148.a, SequenceMachineLib.rec_of_lt]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hf6 : ∀ x : ℤ, ⌊(x : ℚ) / 6⌋ = x / 6 := by
        intro x
        rw [Int.floor_eq_iff]
        have h1 : x / 6 * 6 ≤ x := by omega
        have h2 : x < (x / 6 + 1) * 6 := by omega
        have h1q : ((x / 6 * 6 : ℤ) : ℚ) ≤ (x : ℚ) := by exact_mod_cast h1
        have h2q : (x : ℚ) < (((x / 6 + 1) * 6 : ℤ) : ℚ) := by exact_mod_cast h2
        push_cast at h1q h2q
        constructor <;> linarith
      have hf7 : ∀ x : ℤ, ⌊(x : ℚ) / 7⌋ = x / 7 := by
        intro x
        rw [Int.floor_eq_iff]
        have h1 : x / 7 * 7 ≤ x := by omega
        have h2 : x < (x / 7 + 1) * 7 := by omega
        have h1q : ((x / 7 * 7 : ℤ) : ℚ) ≤ (x : ℚ) := by exact_mod_cast h1
        have h2q : (x : ℚ) < (((x / 7 + 1) * 7 : ℤ) : ℚ) := by exact_mod_cast h2
        push_cast at h1q h2q
        constructor <;> linarith
      have hf7' : ∀ y : ℤ, ⌊(1 - (y : ℚ)) / 7⌋ = (1 - y) / 7 := by
        intro y
        have hy : (1 - (y : ℚ)) = ((1 - y : ℤ) : ℚ) := by simp
        rw [hy, hf7]
      have key6 : ∀ k : ℕ, ⌊(((k : ℤ) : ℚ) - 3) / 6⌋ = ((k : ℤ) - 3) / 6 := by
        intro k
        have hcast : (((k : ℤ) : ℚ) - 3) = (((k : ℤ) - 3 : ℤ) : ℚ) := by push_cast; ring
        rw [hcast]
        exact hf6 _
      have ihprev := ih m (by omega)
      have hrec : P6575249719754784480.a (m + 1) =
          ((m + 1 : ℕ) : ℤ) - ⌊(1 - (P6575249719754784480.a m : ℚ)) / 7⌋ := by
        simp only [P6575249719754784480.a]
        rw [SequenceMachineLib.rec_of_le ([0] : List ℤ) _ (by omega : 1 ≤ m + 1)]
        simp
      rw [hrec, ihprev]
      simp only [A047318, A047318.P2905461629642307148.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [key6 m, key6 (m + 1), hf7']
      push_cast
      omega
