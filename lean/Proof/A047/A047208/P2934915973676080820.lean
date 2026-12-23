import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5-floor(1/2-a(n-2))` with `a(0)=0, a(1)=4` -/
theorem A047208.P2934915973676080820.correct : A047208.P2934915973676080820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> simp [P2934915973676080820.a, A047208, A047208.P14497428806713299572.a, SequenceMachineLib.rec_of_lt]
    · have h2le : 2 ≤ n := by omega
      have hprevlt : n - 2 < n := by omega
      have hA : ∀ m, A047208 (m + 1) = (A047208.P14497428806713299572.a m : ℤ) := by
        intro m
        simp [A047208]
      have hi : P2934915973676080820.a (n - 2) = (A047208.P14497428806713299572.a (n - 2) : ℤ) := by
        have h := ih (n - 2) hprevlt
        rwa [hA (n - 2)] at h
      have hfloor : ∀ k : ℤ, ⌊(1 : ℚ) / 2 - (k : ℚ)⌋ = -k := by
        intro k
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have eP : P2934915973676080820.a n = 5 - ⌊(1 : ℚ) / 2 - (P2934915973676080820.a (n - 2) : ℚ)⌋ := by
        simp only [P2934915973676080820.a]
        rw [SequenceMachineLib.rec_of_le ([0, 4] : List ℤ) _ h2le]
        simp [hprevlt]
      have eB : A047208.P14497428806713299572.a n = A047208.P14497428806713299572.a (n - 2) + 5 := by
        simp only [A047208.P14497428806713299572.a]
        rw [SequenceMachineLib.rec_of_le ([0, 4] : List ℕ) _ h2le]
        simp [hprevlt]
      rw [eP, hA n, eB, hfloor, hi]
      push_cast
      ring
