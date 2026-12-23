import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2%gcd(4, n)+1]-2` -/
theorem A047227.P13964413553108089733.correct : A047227.P13964413553108089733.Spec := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  have hA : ∀ m : ℕ, A047227 (m + 1) =
      A047227.P11666463329436393676.a m := by
    intro m
    simp [A047227]
  rw [hA n]
  by_cases hn : n < 5
  · interval_cases n <;>
      norm_num [P13964413553108089733.a, P13964413553108089733.f1,
        A047227.P11666463329436393676.a,
        SequenceMachineLib.rec_of_lt, Finset.sum_range_succ]
  · have ha_eq : ∀ k : ℕ, P13964413553108089733.a k =
        ((∑ j ∈ Finset.range (k + 1), P13964413553108089733.f1 j : ℕ) : ℤ) - 2 := by
      intro k
      simp [P13964413553108089733.a]
    have hper : P13964413553108089733.f1 n =
        P13964413553108089733.f1 (n - 4) := by
      have hgcd : Nat.gcd 4 n = Nat.gcd 4 (n - 4) := by
        have hmod : (n - 4) % 4 = n % 4 := by omega
        have e1 : Nat.gcd 4 n = Nat.gcd 4 (n % 4) := by
          rw [Nat.gcd_rec 4 n, Nat.gcd_comm]
        have e2 : Nat.gcd 4 (n - 4) = Nat.gcd 4 ((n - 4) % 4) := by
          rw [Nat.gcd_rec 4 (n - 4), Nat.gcd_comm]
        rw [e1, e2, hmod]
      simp only [P13964413553108089733.f1, SequenceMachineLib.memo_apply, hgcd]
    have hsum_n : (∑ j ∈ Finset.range (n + 1), P13964413553108089733.f1 j) =
        (∑ j ∈ Finset.range (n - 1 + 1), P13964413553108089733.f1 j) +
          P13964413553108089733.f1 n := by
      have e : n - 1 + 1 = n := by omega
      rw [e, Finset.sum_range_succ]
    have hsum_4 : (∑ j ∈ Finset.range (n - 4 + 1), P13964413553108089733.f1 j) =
        (∑ j ∈ Finset.range (n - 5 + 1), P13964413553108089733.f1 j) +
          P13964413553108089733.f1 (n - 4) := by
      have e : n - 5 + 1 = n - 4 := by omega
      rw [e, Finset.sum_range_succ]
    have hlen : ([1, 2, 3, 4, 7] : List ℤ).length ≤ n := by
      simp
      omega
    have hrec : A047227.P11666463329436393676.a n =
        A047227.P11666463329436393676.a (n - 1) +
          A047227.P11666463329436393676.a (n - 4) -
          A047227.P11666463329436393676.a (n - 5) := by
      have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 2, 3, 4, 7]
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
      have h1 : n - 1 < n := by omega
      have h4 : n - 4 < n := by omega
      have h5 : n - 5 < n := by omega
      simpa [A047227.P11666463329436393676.a, h1, h4, h5] using h
    have ih1 : P13964413553108089733.a (n - 1) =
        A047227.P11666463329436393676.a (n - 1) := by
      have h := ih (n - 1) (by omega)
      rwa [hA (n - 1)] at h
    have ih4 : P13964413553108089733.a (n - 4) =
        A047227.P11666463329436393676.a (n - 4) := by
      have h := ih (n - 4) (by omega)
      rwa [hA (n - 4)] at h
    have ih5 : P13964413553108089733.a (n - 5) =
        A047227.P11666463329436393676.a (n - 5) := by
      have h := ih (n - 5) (by omega)
      rwa [hA (n - 5)] at h
    rw [hrec, ← ih1, ← ih4, ← ih5]
    rw [ha_eq n, ha_eq (n - 1), ha_eq (n - 4), ha_eq (n - 5),
      hsum_n, hsum_4, hper]
    push_cast
    ring
