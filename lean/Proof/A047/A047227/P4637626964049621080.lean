import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*floor(n/4)+1+n` -/
theorem A047227.P4637626964049621080.correct : A047227.P4637626964049621080.Spec := by
  intro n
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 4⌋ = (((k / 4) : ℕ) : ℤ) := by
    intro k
    have h1 : ((k / 4 : ℕ) : ℚ) ≤ (k : ℚ) / 4 := by
      have h : 4 * (k / 4) ≤ k := by omega
      have hq : ((4 * (k / 4) : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h
      push_cast at hq
      linarith
    have h2 : (k : ℚ) / 4 < ((k / 4 : ℕ) : ℚ) + 1 := by
      have h : k < 4 * (k / 4) + 4 := by omega
      have hq : (k : ℚ) < ((4 * (k / 4) + 4 : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hq
      linarith
    rw [Int.floor_eq_iff]
    constructor
    · push_cast
      exact h1
    · push_cast
      exact h2
  refine Nat.strong_induction_on n ?_
  intro n IH
  have hA : ∀ m : ℕ, A047227 (m + 1) = A047227.P11666463329436393676.a m := by
    intro m
    simp [A047227]
  have hf : ∀ m : ℕ, P4637626964049621080.a m =
      2 * (((m / 4) : ℕ) : ℤ) + 1 + (m : ℤ) := by
    intro m
    simp only [P4637626964049621080.a, SequenceMachineLib.memo_apply, hfloor]
  rw [hf n, hA n]
  by_cases hn : n < 5
  · interval_cases n <;>
      simp [A047227.P11666463329436393676.a, SequenceMachineLib.rec_of_lt] <;>
      norm_num
  · have h5 : 5 ≤ n := by omega
    have hlen : ([1, 2, 3, 4, 7] : List ℤ).length ≤ n := by simpa using h5
    have hstep : A047227.P11666463329436393676.a n =
        A047227.P11666463329436393676.a (n - 1) +
        A047227.P11666463329436393676.a (n - 4) -
        A047227.P11666463329436393676.a (n - 5) := by
      have h := SequenceMachineLib.rec_of_le ([1, 2, 3, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
      simp only [A047227.P11666463329436393676.a]
      dsimp only at h
      rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
        if_pos (show n - 5 < n by omega)] at h
      exact h
    rw [hstep]
    have ih1 := IH (n - 1) (by omega)
    have ih4 := IH (n - 4) (by omega)
    have ih5 := IH (n - 5) (by omega)
    rw [hA (n - 1)] at ih1
    rw [hA (n - 4)] at ih4
    rw [hA (n - 5)] at ih5
    rw [← ih1, ← ih4, ← ih5, hf (n - 1), hf (n - 4), hf (n - 5)]
    omega
