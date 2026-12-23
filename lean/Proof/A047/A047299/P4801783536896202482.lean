import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((7*n-a(n-1))/4)` with `a(0)=0` -/
theorem A047299.P4801783536896202482.correct : A047299.P4801783536896202482.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hA : ∀ k : ℕ, A047299 (k + 1) = ⌊(((7 * (k : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ := by
      intro k
      have hk : k + 1 - 1 = k := by omega
      simp only [A047299, A047299.P833141866872838248.a, SequenceMachineLib.memo_apply, hk]
      congr 1
      push_cast
      ring
    by_cases hn : n < 1
    · interval_cases n
      simp [P4801783536896202482.a, A047299, A047299.P833141866872838248.a, SequenceMachineLib.rec_of_lt]
      exact (Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩).symm
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have ihprev := ih m (by omega)
      rw [hA m] at ihprev
      have hrec : P4801783536896202482.a (m + 1) =
          ⌊(((7 * ((m + 1 : ℕ) : ℤ) - P4801783536896202482.a m : ℤ) : ℚ) / 4)⌋ := by
        simp only [P4801783536896202482.a]
        rw [SequenceMachineLib.rec_of_le ([0] : List ℤ) _ (by omega : 1 ≤ m + 1)]
        simp
      rw [hrec, ihprev, hA (m + 1)]
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ m = 5 * q + r :=
        ⟨m / 5, m % 5, Nat.mod_lt m (by norm_num), by omega⟩
      interval_cases r
      · have hi : ⌊(((7 * ((5 * q + 0 : ℕ) : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ = 7 * (q : ℤ) := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        have ho : ⌊(((7 * ((5 * q + 0 + 1 : ℕ) : ℤ) - (7 * (q : ℤ)) : ℤ) : ℚ) / 4)⌋ = 7 * (q : ℤ) + 1 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        have hrhs : ⌊(((7 * ((5 * q + 0 + 1 : ℕ) : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ = 7 * (q : ℤ) + 1 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        rw [hi, ho, hrhs]
      · have hi : ⌊(((7 * ((5 * q + 1 : ℕ) : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ = 7 * (q : ℤ) + 1 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        have ho : ⌊(((7 * ((5 * q + 1 + 1 : ℕ) : ℤ) - (7 * (q : ℤ) + 1) : ℤ) : ℚ) / 4)⌋ = 7 * (q : ℤ) + 3 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        have hrhs : ⌊(((7 * ((5 * q + 1 + 1 : ℕ) : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ = 7 * (q : ℤ) + 3 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        rw [hi, ho, hrhs]
      · have hi : ⌊(((7 * ((5 * q + 2 : ℕ) : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ = 7 * (q : ℤ) + 3 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        have ho : ⌊(((7 * ((5 * q + 2 + 1 : ℕ) : ℤ) - (7 * (q : ℤ) + 3) : ℤ) : ℚ) / 4)⌋ = 7 * (q : ℤ) + 4 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        have hrhs : ⌊(((7 * ((5 * q + 2 + 1 : ℕ) : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ = 7 * (q : ℤ) + 4 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        rw [hi, ho, hrhs]
      · have hi : ⌊(((7 * ((5 * q + 3 : ℕ) : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ = 7 * (q : ℤ) + 4 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        have ho : ⌊(((7 * ((5 * q + 3 + 1 : ℕ) : ℤ) - (7 * (q : ℤ) + 4) : ℤ) : ℚ) / 4)⌋ = 7 * (q : ℤ) + 6 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        have hrhs : ⌊(((7 * ((5 * q + 3 + 1 : ℕ) : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ = 7 * (q : ℤ) + 6 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        rw [hi, ho, hrhs]
      · have hi : ⌊(((7 * ((5 * q + 4 : ℕ) : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ = 7 * (q : ℤ) + 6 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        have ho : ⌊(((7 * ((5 * q + 4 + 1 : ℕ) : ℤ) - (7 * (q : ℤ) + 6) : ℤ) : ℚ) / 4)⌋ = 7 * (q : ℤ) + 7 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        have hrhs : ⌊(((7 * ((5 * q + 4 + 1 : ℕ) : ℤ) + 2 : ℤ) : ℚ) / 5)⌋ = 7 * (q : ℤ) + 7 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith
        rw [hi, ho, hrhs]
