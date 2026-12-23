import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(5, dr(6*n))]` -/
theorem A047258.P11045161780281393045.correct : A047258.P11045161780281393045.Spec := by
  unfold P11045161780281393045.Spec
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hA : ∀ m, A047258 (m + 1) = P9073791806533743364.a m := by
      intro m
      simp [A047258]
    rw [hA n]
    have hf0 : P11045161780281393045.f1 0 = 0 := by decide
    have hf1 : P11045161780281393045.f1 1 = 4 := by decide
    have hf2 : P11045161780281393045.f1 2 = 1 := by decide
    have hf3 : P11045161780281393045.f1 3 = 1 := by decide
    have hr0 : P9073791806533743364.a 0 = 0 := by
      unfold P9073791806533743364.a
      exact SequenceMachineLib.rec_of_lt _ _ (by decide)
    have hr1 : P9073791806533743364.a 1 = 4 := by
      unfold P9073791806533743364.a
      exact SequenceMachineLib.rec_of_lt _ _ (by decide)
    have hr2 : P9073791806533743364.a 2 = 5 := by
      unfold P9073791806533743364.a
      exact SequenceMachineLib.rec_of_lt _ _ (by decide)
    have hr3 : P9073791806533743364.a 3 = 6 := by
      unfold P9073791806533743364.a
      exact SequenceMachineLib.rec_of_lt _ _ (by decide)
    have ha0 : P11045161780281393045.a 0 = 0 := by
      simp [P11045161780281393045.a, hf0]
    have ha1 : P11045161780281393045.a 1 = 4 := by
      simp [P11045161780281393045.a, Finset.sum_range_succ, hf0, hf1]
    have ha2 : P11045161780281393045.a 2 = 5 := by
      simp [P11045161780281393045.a, Finset.sum_range_succ, hf0, hf1, hf2]
    have ha3 : P11045161780281393045.a 3 = 6 := by
      simp [P11045161780281393045.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
    by_cases hn : n < 4
    · interval_cases n
      · norm_num [ha0, hr0]
      · norm_num [ha1, hr1]
      · norm_num [ha2, hr2]
      · norm_num [ha3, hr3]
    · have hn4 : 4 ≤ n := by omega
      have hn4le : ([0, 4, 5, 6] : List ℤ).length ≤ n := hn4
      have hrec : P9073791806533743364.a n =
          P9073791806533743364.a (n - 1) + P9073791806533743364.a (n - 3) -
            P9073791806533743364.a (n - 4) := by
        unfold P9073791806533743364.a
        rw [SequenceMachineLib.rec_of_le _ _ hn4le]
        simp [show n - 1 < n by omega, show n - 3 < n by omega,
          show n - 4 < n by omega]
      have hsum : ∀ m, 1 ≤ m → P11045161780281393045.a m =
          P11045161780281393045.a (m - 1) + P11045161780281393045.f1 m := by
        intro m hm
        simp only [P11045161780281393045.a, SequenceMachineLib.memo_apply]
        rw [show m - 1 + 1 = m by omega, Finset.sum_range_succ]
      have hsnZ : (P11045161780281393045.a n : ℤ) =
          (P11045161780281393045.a (n - 1) : ℤ) +
            (P11045161780281393045.f1 n : ℤ) := by
        have h := hsum n (by omega)
        exact_mod_cast h
      have hsmZ : (P11045161780281393045.a (n - 3) : ℤ) =
          (P11045161780281393045.a (n - 4) : ℤ) +
            (P11045161780281393045.f1 (n - 3) : ℤ) := by
        have h := hsum (n - 3) (by omega)
        have h' : n - 3 - 1 = n - 4 := by omega
        rw [h'] at h
        exact_mod_cast h
      have hper : P11045161780281393045.f1 n =
          P11045161780281393045.f1 (n - 3) := by
        obtain ⟨k, rfl, hk1⟩ : ∃ k, n = k + 3 ∧ 1 ≤ k :=
          ⟨n - 3, by omega, by omega⟩
        simp only [Nat.add_sub_cancel]
        have hne1 : (6 * ((k + 3 : ℕ) : ℤ)) ≠ 0 := by omega
        have hne2 : (6 * (k : ℤ)) ≠ 0 := by omega
        have e1 : (6 * ((k + 3 : ℕ) : ℤ)).natAbs = 6 * (k + 3) := by omega
        have e2 : (6 * (k : ℤ)).natAbs = 6 * k := by omega
        have hdr : SequenceMachineLib.digitalRoot (6 * ((k + 3 : ℕ) : ℤ)) =
            SequenceMachineLib.digitalRoot (6 * (k : ℤ)) := by
          unfold SequenceMachineLib.digitalRoot
          rw [if_neg hne1, if_neg hne2, e1, e2]
          omega
        unfold P11045161780281393045.f1
        simp only [SequenceMachineLib.memo_apply]
        rw [hdr]
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      rw [hA] at ih1 ih3 ih4
      rw [hrec, ← ih1, ← ih3, ← ih4, hsnZ, hsmZ, hper]
      ring
