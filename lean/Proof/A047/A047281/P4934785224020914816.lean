import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-3)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=6, a(3)=7` -/
theorem A047281.P4934785224020914816.correct : A047281.P4934785224020914816.Spec := by
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 3⌋ = ((k / 3 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    constructor
    · have h : k / 3 * 3 ≤ k := by omega
      have h2 : (((k / 3 : ℕ) : ℤ) : ℚ) * 3 ≤ (k : ℚ) := by
        exact_mod_cast h
      linarith
    · have h : k < 3 * (k / 3 + 1) := by omega
      have h2 : (k : ℚ) < 3 * ((((k / 3 : ℕ) : ℤ) : ℚ) + 1) := by
        exact_mod_cast h
      linarith
  have hRHS : ∀ k : ℕ, A047281 (k + 1) =
      3 * (k : ℤ) - 2 * ((k / 3 : ℕ) : ℤ) := by
    intro k
    simp [A047281, A047281.P516580499956932432.a, hfloor]
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    rw [hRHS n]
    by_cases hn : n < 4
    · interval_cases n <;> simp [P4934785224020914816.a, SequenceMachineLib.rec_of_lt]
    · have hn4 : 4 ≤ n := by omega
      have hrec : P4934785224020914816.a n =
          P4934785224020914816.a (n - 1) + P4934785224020914816.a (n - 3) -
            P4934785224020914816.a (n - 4) := by
        have h := SequenceMachineLib.rec_of_le ([0, 3, 6, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn4)
        have h1 : n - 1 < n := by omega
        have h2 : n - 3 < n := by omega
        have h3 : n - 4 < n := by omega
        simpa [P4934785224020914816.a, h1, h2, h3] using h
      have IH1 := IH (n - 1) (by omega)
      have IH3 := IH (n - 3) (by omega)
      have IH4 := IH (n - 4) (by omega)
      rw [hrec, IH1, IH3, IH4, hRHS (n - 1), hRHS (n - 3), hRHS (n - 4)]
      omega
