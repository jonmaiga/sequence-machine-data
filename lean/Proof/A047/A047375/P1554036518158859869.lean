import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, (1-n)%3)]-1` -/
theorem A047375.P1554036518158859869.correct : A047375.P1554036518158859869.Spec := by
  intro n
  have hA : ∀ m : ℕ, A047375 (m + 1) = P15012479228159849092.a m := by
    intro m
    simp [A047375]
  rw [hA n]
  have hf_period : ∀ m : ℕ, 1 ≤ m →
      P1554036518158859869.f1 (m + 3) = P1554036518158859869.f1 m := by
    intro m hm
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    subst hk
    have key : ∀ t : ℕ, Int.tmod (t : ℤ) 3 = (((t % 3 : ℕ)) : ℤ) := by
      intro t
      rw [Int.tmod_eq_emod_of_nonneg (by positivity)]
      simp
    have ht1 : Int.tmod (1 - (((k + 1 + 3 : ℕ)) : ℤ)) 3 =
        -(((k % 3 : ℕ)) : ℤ) := by
      have e : (1 - (((k + 1 + 3 : ℕ)) : ℤ)) = -(((k + 3 : ℕ)) : ℤ) := by
        push_cast
        ring
      rw [e]
      first
        | rw [Int.neg_tmod]
        | rw [Int.tmod_neg]
      rw [key]
      have hnat : (k + 3) % 3 = k % 3 := by omega
      rw [hnat]
    have ht2 : Int.tmod (1 - (((k + 1 : ℕ)) : ℤ)) 3 =
        -(((k % 3 : ℕ)) : ℤ) := by
      have e : (1 - (((k + 1 : ℕ)) : ℤ)) = -((k : ℤ)) := by
        push_cast
        ring
      rw [e]
      first
        | rw [Int.neg_tmod]
        | rw [Int.tmod_neg]
      rw [key]
    simp only [P1554036518158859869.f1, SequenceMachineLib.memo_apply]
    rw [ht1, ht2]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn4 : n < 4
    · interval_cases n <;>
        simp only [P1554036518158859869.a, P1554036518158859869.f1,
          P15012479228159849092.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ] <;>
        rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num)] <;>
        norm_num <;> decide
    · have hn4' : 4 ≤ n := by omega
      have hlen : ([0, 4, 5, 7] : List ℤ).length ≤ n := by
        simpa using hn4'
      have hR : P15012479228159849092.a n =
          P15012479228159849092.a (n - 1) + P15012479228159849092.a (n - 3) -
            P15012479228159849092.a (n - 4) := by
        simp only [P15012479228159849092.a]
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        dsimp only
        rw [if_pos (show n - 1 < n by omega),
          if_pos (show n - 3 < n by omega),
          if_pos (show n - 4 < n by omega)]
      have hsum1 : P1554036518158859869.a n =
          P1554036518158859869.a (n - 1) +
            ((P1554036518158859869.f1 n : ℕ) : ℤ) := by
        simp only [P1554036518158859869.a, SequenceMachineLib.memo_apply]
        rw [show n - 1 + 1 = n by omega, Finset.sum_range_succ]
        push_cast
        ring
      have hsum3 : P1554036518158859869.a (n - 3) =
          P1554036518158859869.a (n - 4) +
            ((P1554036518158859869.f1 (n - 3) : ℕ) : ℤ) := by
        simp only [P1554036518158859869.a, SequenceMachineLib.memo_apply]
        rw [show n - 4 + 1 = n - 3 by omega, Finset.sum_range_succ]
        push_cast
        ring
      have hper : P1554036518158859869.f1 n =
          P1554036518158859869.f1 (n - 3) := by
        have h := hf_period (n - 3) (by omega)
        rwa [show n - 3 + 3 = n by omega] at h
      have hperZ : ((P1554036518158859869.f1 n : ℕ) : ℤ) =
          ((P1554036518158859869.f1 (n - 3) : ℕ) : ℤ) := by
        rw [hper]
      have hmain : P1554036518158859869.a n =
          P1554036518158859869.a (n - 1) + P1554036518158859869.a (n - 3) -
            P1554036518158859869.a (n - 4) := by omega
      rw [hmain, hR, ih (n - 1) (by omega), ih (n - 3) (by omega),
        ih (n - 4) (by omega)]
