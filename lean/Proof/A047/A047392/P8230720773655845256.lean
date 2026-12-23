import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `n-floor(a(n-1)/(2/3-3))` with `a(0)=0` -/
theorem A047392.P8230720773655845256.correct : A047392.P8230720773655845256.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 1
    · interval_cases n
      simp [P8230720773655845256.a, A047392, A047392.P7919398381241261674.a, SequenceMachineLib.rec_of_lt]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have ihprev := ih m (by omega)
      have hrec : P8230720773655845256.a (m + 1) =
          ((m + 1 : ℕ) : ℤ) - ⌊(P8230720773655845256.a m : ℚ) / ((2 : ℚ) / 3 - 3)⌋ := by
        simp only [P8230720773655845256.a]
        rw [SequenceMachineLib.rec_of_le ([0] : List ℤ) _ (by omega : 1 ≤ m + 1)]
        simp
      have hA : ∀ k : ℕ, A047392 (k + 1) = (k : ℤ) + ⌊(3 * (k : ℚ)) / 4⌋ := by
        intro k
        simp [A047392, A047392.P7919398381241261674.a]
      have hdiv : ∀ x : ℚ, x / ((2 : ℚ) / 3 - 3) = -3 * x / 7 := by
        intro x
        rw [show ((2 : ℚ) / 3 - 3) = -7 / 3 by norm_num]
        ring
      have hF3 : ⌊(((m : ℤ) + ⌊(3 * (m : ℚ)) / 4⌋ : ℤ) : ℚ) / ((2 : ℚ) / 3 - 3)⌋ =
          -⌊(3 * ((m + 1 : ℕ) : ℚ)) / 4⌋ := by
        obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ m = 4 * q + r :=
          ⟨m / 4, m % 4, by omega, by omega⟩
        interval_cases r
        · have hf : ⌊3 * ((4 * q + 0 : ℕ) : ℚ) / 4⌋ = 3 * (q : ℤ) := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          have hF : ⌊3 * ((4 * q + 0 + 1 : ℕ) : ℚ) / 4⌋ = 3 * (q : ℤ) := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          rw [hf, hF, hdiv, Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        · have hf : ⌊3 * ((4 * q + 1 : ℕ) : ℚ) / 4⌋ = 3 * (q : ℤ) := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          have hF : ⌊3 * ((4 * q + 1 + 1 : ℕ) : ℚ) / 4⌋ = 3 * (q : ℤ) + 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          rw [hf, hF, hdiv, Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        · have hf : ⌊3 * ((4 * q + 2 : ℕ) : ℚ) / 4⌋ = 3 * (q : ℤ) + 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          have hF : ⌊3 * ((4 * q + 2 + 1 : ℕ) : ℚ) / 4⌋ = 3 * (q : ℤ) + 2 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          rw [hf, hF, hdiv, Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        · have hf : ⌊3 * ((4 * q + 3 : ℕ) : ℚ) / 4⌋ = 3 * (q : ℤ) + 2 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          have hF : ⌊3 * ((4 * q + 3 + 1 : ℕ) : ℚ) / 4⌋ = 3 * (q : ℤ) + 3 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          rw [hf, hF, hdiv, Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
      rw [hrec, ihprev, hA m, hA (m + 1), hF3]
      ring
