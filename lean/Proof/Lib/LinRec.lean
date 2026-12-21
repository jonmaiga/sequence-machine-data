import SequenceMachineLib
import Mathlib.Tactic

/-! Two sequences that satisfy the same linear recurrence `f (m + K) = ∑ j < L, c j * f (m + K - (j + 1))` from `K` on
and agree below `K` are equal. With it a closed form is equal to a program with that recurrence, e.g. an ogf: the
closed form satisfies the recurrence by `ring`, the program by `ogf_eq_lags` (`Proof/Lib/OgfRec.lean`), and the first
`K` values are compared one by one. -/

namespace SequenceProof

theorem eq_of_lags {R : Type*} [CommRing R] (f g : ℕ → R) (c : List R) (K : ℕ) (hc : c.length ≤ K)
    (hf : ∀ m, f (m + K) = ∑ j ∈ Finset.range c.length, c.getD j 0 * f (m + K - (j + 1)))
    (hg : ∀ m, g (m + K) = ∑ j ∈ Finset.range c.length, c.getD j 0 * g (m + K - (j + 1)))
    (h0 : ∀ n, n < K → f n = g n) (n : ℕ) : f n = g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n K with h | h
    · exact h0 n h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [hf, hg]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih _ (by simp only [Finset.mem_range] at hj; omega)]

end SequenceProof
