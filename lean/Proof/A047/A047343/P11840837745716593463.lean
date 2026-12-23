import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, (1-n)%3+2)]` -/
theorem A047343.P11840837745716593463.correct : A047343.P11840837745716593463.Spec := by
  intro n
  have hf_period : ∀ m : ℕ, 1 ≤ m →
      P11840837745716593463.f1 (m + 3) = P11840837745716593463.f1 m := by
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
    simp only [P11840837745716593463.f1, SequenceMachineLib.memo_apply]
    rw [ht1, ht2]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn4 : n < 4
    · interval_cases n <;>
        simp only [P11840837745716593463.a, P11840837745716593463.f1,
          A047343, P17643466756452464864.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, Finset.sum_range_zero] <;>
        rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num)] <;>
        norm_num <;> decide
    · have hn4' : 4 ≤ n := by omega
      have hlen : ([1, 3, 4, 8] : List ℤ).length ≤ n := by
        simpa using hn4'
      have hR : A047343 (n + 1) =
          A047343 (n - 1 + 1) + A047343 (n - 3 + 1) -
            A047343 (n - 4 + 1) := by
        simp only [A047343, P17643466756452464864.a]
        rw [show n + 1 - 1 = n by omega, show n - 1 + 1 - 1 = n - 1 by omega,
          show n - 3 + 1 - 1 = n - 3 by omega, show n - 4 + 1 - 1 = n - 4 by omega]
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        dsimp only
        rw [if_pos (show n - 1 < n by omega),
          if_pos (show n - 3 < n by omega),
          if_pos (show n - 4 < n by omega)]
      have hsum1 : (P11840837745716593463.a n : ℤ) =
          (P11840837745716593463.a (n - 1) : ℤ) +
            (P11840837745716593463.f1 n : ℤ) := by
        have hnat : P11840837745716593463.a n =
            P11840837745716593463.a (n - 1) + P11840837745716593463.f1 n := by
          simp only [P11840837745716593463.a, SequenceMachineLib.memo_apply]
          rw [show n - 1 + 1 = n by omega, Finset.sum_range_succ]
        exact_mod_cast hnat
      have hsum3 : (P11840837745716593463.a (n - 3) : ℤ) =
          (P11840837745716593463.a (n - 4) : ℤ) +
            (P11840837745716593463.f1 (n - 3) : ℤ) := by
        have hnat : P11840837745716593463.a (n - 3) =
            P11840837745716593463.a (n - 4) + P11840837745716593463.f1 (n - 3) := by
          simp only [P11840837745716593463.a, SequenceMachineLib.memo_apply]
          rw [show n - 4 + 1 = n - 3 by omega, Finset.sum_range_succ]
        exact_mod_cast hnat
      have hper : P11840837745716593463.f1 n =
          P11840837745716593463.f1 (n - 3) := by
        have h := hf_period (n - 3) (by omega)
        rwa [show n - 3 + 3 = n by omega] at h
      have hperZ : (P11840837745716593463.f1 n : ℤ) =
          (P11840837745716593463.f1 (n - 3) : ℤ) := by
        exact_mod_cast hper
      have hmain : (P11840837745716593463.a n : ℤ) =
          (P11840837745716593463.a (n - 1) : ℤ) +
            (P11840837745716593463.a (n - 3) : ℤ) -
            (P11840837745716593463.a (n - 4) : ℤ) := by omega
      rw [hmain, hR, ih (n - 1) (by omega), ih (n - 3) (by omega),
        ih (n - 4) (by omega)]
