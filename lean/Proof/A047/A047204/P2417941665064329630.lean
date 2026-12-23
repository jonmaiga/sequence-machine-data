import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5-floor(1/2-a(n-2))` with `a(0)=3, a(1)=4` -/
theorem A047204.P2417941665064329630.correct : A047204.P2417941665064329630.Spec := by
  intro n
  have hA : ∀ k : ℕ, A047204 (k + 1) = A047204.P10850442423767892952.a k := by
    intro k
    simp [A047204]
  have haP0 : P2417941665064329630.a 0 = 3 := by
    simp [P2417941665064329630.a, SequenceMachineLib.rec_of_lt]
  have haP1 : P2417941665064329630.a 1 = 4 := by
    simp [P2417941665064329630.a, SequenceMachineLib.rec_of_lt]
  have haB0 : A047204.P10850442423767892952.a 0 = 3 := by
    simp [A047204.P10850442423767892952.a, SequenceMachineLib.rec_of_lt]
  have hBrec : ∀ m : ℕ, 1 ≤ m → A047204.P10850442423767892952.a m =
      (5 * (m + 1) : ℤ) - A047204.P10850442423767892952.a (m - 1) - 3 := by
    intro m hm
    simp only [A047204.P10850442423767892952.a]
    rw [SequenceMachineLib.rec_of_le ([3] : List ℤ) _ hm]
    simp [show m - 1 < m by omega]
  have haB1 : A047204.P10850442423767892952.a 1 = 4 := by
    rw [hBrec 1 (by norm_num)]
    norm_num [haB0]
  have hf : ∀ x : ℤ, ⌊(1 : ℚ) / 2 - (x : ℚ)⌋ = -x := by
    intro x
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hPrec : ∀ m : ℕ, 2 ≤ m → P2417941665064329630.a m =
      5 - ⌊(1 : ℚ) / 2 - (P2417941665064329630.a (m - 2) : ℚ)⌋ := by
    intro m hm
    simp only [P2417941665064329630.a]
    rw [SequenceMachineLib.rec_of_le ([3, 4] : List ℤ) _ hm]
    simp [show m - 2 < m by omega]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n
      · rw [haP0, hA 0, haB0]
      · rw [haP1, hA 1, haB1]
    · have hn2 : 2 ≤ n := by omega
      have hlt2 : n - 2 < n := by omega
      have ih2 : P2417941665064329630.a (n - 2) =
          A047204.P10850442423767892952.a (n - 2) := by
        have h := ih (n - 2) hlt2
        rw [hA (n - 2)] at h
        exact h
      have hBn : A047204.P10850442423767892952.a n =
          5 + A047204.P10850442423767892952.a (n - 2) := by
        have e1 := hBrec n (by omega)
        have e2 := hBrec (n - 1) (by omega)
        have hsub : n - 1 - 1 = n - 2 := by omega
        rw [hsub] at e2
        rw [e1, e2]
        omega
      rw [hA n, hPrec n hn2, hf, ih2, hBn]
      ring
