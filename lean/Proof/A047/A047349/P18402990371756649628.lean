import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-3))]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047349.P18402990371756649628.correct : A047349.P18402990371756649628.Spec := by
  have hf0 : P18402990371756649628.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 3] (fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [P18402990371756649628.f1] using h
  have hf1 : P18402990371756649628.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 3] (fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [P18402990371756649628.f1] using h
  have hf2 : P18402990371756649628.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 3] (fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [P18402990371756649628.f1] using h
  have hf3 : P18402990371756649628.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 3] (fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [P18402990371756649628.f1] using h
  have hfstep3 : ∀ n, 1 ≤ n → P18402990371756649628.f1 (n + 3) = P18402990371756649628.f1 n := by
    intro n hn
    have hlen : ([0, 2, 2, 3] : List ℕ).length ≤ n + 3 := by
      show 4 ≤ n + 3
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 2, 2, 3] (fun n f1 => f1 (n - 3)) (n := n + 3) hlen
    simpa [P18402990371756649628.f1, show n < n + 3 by omega, show n + 3 - 3 = n by omega] using h
  have hT : ∀ m, P18402990371756649628.f1 (m + 1) + P18402990371756649628.f1 (m + 2) + P18402990371756649628.f1 (m + 3) = 7 := by
    intro m
    induction m with
    | zero => simp [hf1, hf2, hf3]
    | succ k ih =>
      have hp : P18402990371756649628.f1 (k + 4) = P18402990371756649628.f1 (k + 1) := hfstep3 (k + 1) (by omega)
      show P18402990371756649628.f1 (k + 2) + P18402990371756649628.f1 (k + 3) + P18402990371756649628.f1 (k + 4) = 7
      omega
  have hfloor : ∀ m : ℕ, ⌊((m + 3 : ℕ) : ℚ) / 3⌋ = ⌊(m : ℚ) / 3⌋ + 1 := by
    intro m
    have heq : ((m + 3 : ℕ) : ℚ) / 3 = (m : ℚ) / 3 + 1 := by
      push_cast
      ring
    rw [heq, Int.floor_add_one]
  have htri : ∀ n,
      ((∑ j ∈ Finset.range (n + 1), P18402990371756649628.f1 j) : ℤ) = ⌊(n : ℚ) / 3⌋ + 2 * (n : ℤ) ∧
      ((∑ j ∈ Finset.range (n + 1 + 1), P18402990371756649628.f1 j) : ℤ) = ⌊((n + 1 : ℕ) : ℚ) / 3⌋ + 2 * ((n + 1 : ℕ) : ℤ) ∧
      ((∑ j ∈ Finset.range (n + 1 + 1 + 1), P18402990371756649628.f1 j) : ℤ) = ⌊((n + 1 + 1 : ℕ) : ℚ) / 3⌋ + 2 * ((n + 1 + 1 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> norm_num [Finset.sum_range_succ, hf0, hf1, hf2]
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      show ((∑ j ∈ Finset.range (k + 3 + 1), P18402990371756649628.f1 j) : ℤ) = ⌊((k + 3 : ℕ) : ℚ) / 3⌋ + 2 * ((k + 3 : ℕ) : ℤ)
      have hsumZ : (∑ j ∈ Finset.range (k + 3 + 1), (P18402990371756649628.f1 j : ℤ)) =
          (∑ j ∈ Finset.range (k + 1), (P18402990371756649628.f1 j : ℤ)) +
            ((P18402990371756649628.f1 (k + 1) : ℤ) + (P18402990371756649628.f1 (k + 2) : ℤ) + (P18402990371756649628.f1 (k + 3) : ℤ)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      have hTz : (P18402990371756649628.f1 (k + 1) : ℤ) + (P18402990371756649628.f1 (k + 2) : ℤ) + (P18402990371756649628.f1 (k + 3) : ℤ) = 7 := by
        exact_mod_cast hT k
      rw [hsumZ, hTz, ih.1, hfloor k]
      push_cast
      ring
  intro n
  have hn := (htri n).1
  have hA : A047349 (n + 1) = ⌊(n : ℚ) / 3⌋ + 2 * (n : ℤ) := by
    simp [A047349, A047349.P15323562708383283295.a]
  rw [hA]
  simp only [P18402990371756649628.a, SequenceMachineLib.memo_apply]
  push_cast
  exact hn
