import Prog.A000.A0000
import Prog.A156.A1562
import Proof.A000.A000002.Facts
import Proof.A156.A156253.Facts

open SequenceMachineLib

/-! From the facts about the two definitions: A156253(n) is the index of the run that holds n when the run lengths
are gcd(A156253(i), 2), and these are the terms of A000002. -/

/-- A156253 n is the least k such that A054353 k = a(1) + ... + a(k) ≥ n, a the Kolakoski sequence A000002: the run
of A000002 that holds position n. -/
theorem A156253.anchor (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, A156253 n = k ∧ IsLeast {j : ℕ | (n : ℤ) ≤ ∑ i ∈ Finset.Icc 1 j, A000002 i} k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, hk, hk'⟩ := A156253.run_exists m
  refine ⟨k + 1, ?_, ?_, fun j hj => ?_⟩
  · rw [A156253.eq_of_run m k hk hk']
    push_cast
    rfl
  · simp only [Set.mem_ofPred_eq, A000002.sum_eq]
    norm_cast
  · simp only [Set.mem_ofPred_eq, A000002.sum_eq] at hj
    norm_cast at hj
    by_contra hlt
    have := Finset.sum_le_sum_of_subset (f := fun i => Int.gcd (A156253 (i + 1)) 2)
      (Finset.range_mono (show j ≤ k by omega))
    omega
