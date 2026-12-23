import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^((2*n)%3)]-1` -/
theorem A047289.P2361590642929820912.correct : A047289.P2361590642929820912.Spec := by
  intro n
  have key : ∀ n, P2361590642929820912.a n = P5125561655512386469.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;>
        norm_num [P2361590642929820912.a, P2361590642929820912.f1,
          P5125561655512386469.a, SequenceMachineLib.memo_apply,
          SequenceMachineLib.rec_of_lt, Finset.sum_range_succ]
    · have hn4 : 4 ≤ n := by omega
      have hsum : ∀ k, 1 ≤ k →
          (∑ j ∈ Finset.range (k + 1), P2361590642929820912.f1 j) =
            (∑ j ∈ Finset.range ((k - 1) + 1), P2361590642929820912.f1 j) +
              P2361590642929820912.f1 k := by
        intro k hk
        have hk1 : (k - 1) + 1 = k := by omega
        rw [hk1, Finset.sum_range_succ]
      have hf : P2361590642929820912.f1 n = P2361590642929820912.f1 (n - 3) := by
        simp only [P2361590642929820912.f1, SequenceMachineLib.memo_apply]
        have hmod : 2 * n % 3 = 2 * (n - 3) % 3 := by omega
        rw [hmod]
      have hL : P2361590642929820912.a n =
          P2361590642929820912.a (n - 1) + P2361590642929820912.a (n - 3) -
            P2361590642929820912.a (n - 4) := by
        have eq1 := hsum n (by omega)
        have eq2 := hsum (n - 3) (by omega)
        have h43 : n - 3 - 1 = n - 4 := by omega
        rw [h43] at eq2
        simp only [P2361590642929820912.a, SequenceMachineLib.memo_apply]
        rw [eq1, eq2, hf]
        push_cast
        ring
      have hB : P5125561655512386469.a n =
          P5125561655512386469.a (n - 1) + P5125561655512386469.a (n - 3) -
            P5125561655512386469.a (n - 4) := by
        have hlen : ([0, 4, 6, 7] : List ℤ).length ≤ n := by
          simp
          omega
        have h1 : n - 1 < n := by omega
        have h2 : n - 3 < n := by omega
        have h3 : n - 4 < n := by omega
        simp only [P5125561655512386469.a]
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp [h1, h2, h3]
      rw [hL, hB, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
  rw [key n]
  simp only [A047289, Nat.add_sub_cancel]
