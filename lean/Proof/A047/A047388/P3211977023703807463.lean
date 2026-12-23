import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(A184552(n)/4)` -/
theorem A047388.P3211977023703807463.correct : A047388.P3211977023703807463.Spec := by
  intro n
  have hB4 : ∀ k : ℕ, A184552.P4508622840731029093.a (k + 4) = A184552.P4508622840731029093.a k + 28 := by
    intro k
    have hlen : ([0, 5, 11, 22] : List ℕ).length ≤ k + 4 := by
      show 4 ≤ k + 4
      omega
    simp only [A184552.P4508622840731029093.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp
  have hDstep : ∀ n : ℕ, 5 ≤ n → A047388.P13589031924745103338.a n = A047388.P13589031924745103338.a (n - 1) + A047388.P13589031924745103338.a (n - 4) - A047388.P13589031924745103338.a (n - 5) := by
    intro n hn
    have hlen : ([0, 1, 2, 5, 7] : List ℤ).length ≤ n := by
      show 5 ≤ n
      exact hn
    simp only [A047388.P13589031924745103338.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simp [h1, h4, h5]
  have hC4 : ∀ k : ℕ, ⌊(A184552 (k + 4) : ℚ) / 4⌋ = ⌊(A184552 k : ℚ) / 4⌋ + 7 := by
    intro k
    have hcast : (A184552 (k + 4) : ℚ) = (A184552 k : ℚ) + 28 := by
      simp only [A184552]
      rw [hB4 k]
      push_cast <;> ring
    rw [hcast]
    have hdiv : ((A184552 k : ℚ) + 28) / 4 = (A184552 k : ℚ) / 4 + 7 := by ring
    rw [hdiv]
    simp [Int.floor_add_intCast]
  have main : ∀ n : ℕ, ⌊(A184552 n : ℚ) / 4⌋ = A047388.P13589031924745103338.a n := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn : n < 5
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num [A184552, A184552.P4508622840731029093.a, A047388.P13589031924745103338.a, SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le, Int.floor_eq_iff]
    · have hn5 : 5 ≤ n := by omega
      rw [hDstep n hn5, ← ih (n - 1) (by omega), ← ih (n - 4) (by omega), ← ih (n - 5) (by omega)]
      have hCn := hC4 (n - 4)
      rw [show n - 4 + 4 = n by omega] at hCn
      have hCnm1 := hC4 (n - 5)
      rw [show n - 5 + 4 = n - 1 by omega] at hCnm1
      omega
  simpa [A047388.P3211977023703807463.a, A047388] using main n
