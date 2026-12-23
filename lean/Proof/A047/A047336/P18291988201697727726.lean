import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4^and(1, n)]+n` -/
theorem A047336.P18291988201697727726.correct : A047336.P18291988201697727726.Spec := by
  intro n
  have hland : ∀ j : ℕ, Nat.land 1 j = j % 2 := by
    intro j
    first | omega | simp | simp [Nat.land_comm]
  have hpair : ∀ j : ℕ, P18291988201697727726.f1 j + P18291988201697727726.f1 (j + 1) = 5 := by
    intro j
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have hj1 : (j + 1) % 2 = 1 := by omega
      simp [P18291988201697727726.f1, hland, hj, hj1]
    · have hj1 : (j + 1) % 2 = 0 := by omega
      simp [P18291988201697727726.f1, hland, hj, hj1]
  have ha0 : P18291988201697727726.a 0 = 1 := by
    simp [P18291988201697727726.a, P18291988201697727726.f1]
  have ha1 : P18291988201697727726.a 1 = 6 := by
    simp [P18291988201697727726.a, P18291988201697727726.f1, Finset.sum_range_succ]
  have ha2 : ∀ k : ℕ, P18291988201697727726.a (k + 2) = P18291988201697727726.a k + 7 := by
    intro k
    have hp : P18291988201697727726.f1 (k + 1) + P18291988201697727726.f1 (k + 2) = 5 :=
      hpair (k + 1)
    have hsum : (∑ j ∈ Finset.range (k + 2 + 1), P18291988201697727726.f1 j)
        = (∑ j ∈ Finset.range (k + 1), P18291988201697727726.f1 j)
          + P18291988201697727726.f1 (k + 1) + P18291988201697727726.f1 (k + 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [P18291988201697727726.a, SequenceMachineLib.memo_apply]
    rw [hsum]
    omega
  have hb0 : P15188184093084542706.a 0 = 1 := by
    have hlt : (0 : ℕ) < ([1, 6] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt ([1, 6] : List ℕ)
      (fun n a => a (n - 2) + 7) hlt
    simpa [P15188184093084542706.a] using h
  have hb1 : P15188184093084542706.a 1 = 6 := by
    have hlt : (1 : ℕ) < ([1, 6] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt ([1, 6] : List ℕ)
      (fun n a => a (n - 2) + 7) hlt
    simpa [P15188184093084542706.a] using h
  have hb2 : ∀ k : ℕ, P15188184093084542706.a (k + 2) = P15188184093084542706.a k + 7 := by
    intro k
    have hk : k < k + 2 := by omega
    have hlen : ([1, 6] : List ℕ).length ≤ k + 2 := by
      have h2 : ([1, 6] : List ℕ).length = 2 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([1, 6] : List ℕ)
      (fun n a => a (n - 2) + 7) hlen
    simpa [P15188184093084542706.a, hk] using h
  have hpair_ind : ∀ n : ℕ, P18291988201697727726.a n = P15188184093084542706.a n ∧
      P18291988201697727726.a (n + 1) = P15188184093084542706.a (n + 1) := by
    intro n
    induction n with
    | zero =>
      exact ⟨ha0.trans hb0.symm, ha1.trans hb1.symm⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e1 : P18291988201697727726.a (k + 1 + 1) = P18291988201697727726.a k + 7 := ha2 k
      have e2 : P15188184093084542706.a (k + 1 + 1) = P15188184093084542706.a k + 7 := hb2 k
      rw [e1, e2, ih.1]
  have key : ∀ n : ℕ, P18291988201697727726.a n = P15188184093084542706.a n :=
    fun n => (hpair_ind n).1
  have hA : A047336 (n + 1) = (P15188184093084542706.a n : ℤ) := by
    simp [A047336]
  rw [hA, key n]
