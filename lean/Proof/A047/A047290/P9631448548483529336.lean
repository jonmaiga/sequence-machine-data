import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, a(n-3))]` with `a(0)=1, a(1)=3, a(2)=2, a(3)=2` -/
theorem A047290.P9631448548483529336.correct : A047290.P9631448548483529336.Spec := by
  have hf0 : P9631448548483529336.f1 0 = 1 := by
    unfold P9631448548483529336.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf1 : P9631448548483529336.f1 1 = 3 := by
    unfold P9631448548483529336.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf2 : P9631448548483529336.f1 2 = 2 := by
    unfold P9631448548483529336.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf3 : P9631448548483529336.f1 3 = 2 := by
    unfold P9631448548483529336.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hB0 : A047290.P11639142767701479755.a 0 = 1 := by
    unfold A047290.P11639142767701479755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hB1 : A047290.P11639142767701479755.a 1 = 4 := by
    unfold A047290.P11639142767701479755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hB2 : A047290.P11639142767701479755.a 2 = 6 := by
    unfold A047290.P11639142767701479755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hB3 : A047290.P11639142767701479755.a 3 = 8 := by
    unfold A047290.P11639142767701479755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf_step : ∀ n : ℕ, 4 ≤ n →
      P9631448548483529336.f1 n = Nat.gcd 6 (P9631448548483529336.f1 (n - 3)) := by
    intro n hn
    unfold P9631448548483529336.f1
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 3 < n by omega]
  have hB_step : ∀ n : ℕ, 4 ≤ n →
      A047290.P11639142767701479755.a n =
        A047290.P11639142767701479755.a (n - 1) +
        A047290.P11639142767701479755.a (n - 3) -
        A047290.P11639142767701479755.a (n - 4) := by
    intro n hn
    unfold A047290.P11639142767701479755.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hf_mem : ∀ n : ℕ, 1 ≤ n →
      P9631448548483529336.f1 n = 2 ∨ P9631448548483529336.f1 n = 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hlt : n < 4
      · interval_cases n
        · exact Or.inr hf1
        · exact Or.inl hf2
        · exact Or.inl hf3
      · have hge : 4 ≤ n := by omega
        rw [hf_step n (by omega)]
        have hprev := ih (n - 3) (by omega) (by omega)
        rcases hprev with h | h <;> rw [h] <;> decide
  have hf_period : ∀ n : ℕ, 1 ≤ n →
      P9631448548483529336.f1 (n + 3) = P9631448548483529336.f1 n := by
    intro n hn
    have hge : 4 ≤ n + 3 := by omega
    rw [hf_step (n + 3) hge, show n + 3 - 3 = n by omega]
    rcases hf_mem n hn with h | h <;> rw [h] <;> decide
  have hsum_succ : ∀ m : ℕ, (P9631448548483529336.a (m + 1) : ℤ) =
      (P9631448548483529336.a m : ℤ) + (P9631448548483529336.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P9631448548483529336.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    push_cast
    ring
  have hmain : ∀ n : ℕ, (P9631448548483529336.a n : ℤ) =
      A047290.P11639142767701479755.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hlt : n < 4
      · interval_cases n <;>
          simp [P9631448548483529336.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ,
            hf0, hf1, hf2, hf3, hB0, hB1, hB2, hB3]
      · have hge : 4 ≤ n := by omega
        have hn1 : (P9631448548483529336.a n : ℤ) =
            (P9631448548483529336.a (n - 1) : ℤ) + (P9631448548483529336.f1 n : ℤ) := by
          have h := hsum_succ (n - 1)
          rwa [show n - 1 + 1 = n by omega] at h
        have hdiff : (P9631448548483529336.f1 (n - 3) : ℤ) =
            (P9631448548483529336.a (n - 3) : ℤ) - (P9631448548483529336.a (n - 4) : ℤ) := by
          have h := hsum_succ (n - 4)
          rw [show n - 4 + 1 = n - 3 by omega] at h
          linarith
        have hfn : P9631448548483529336.f1 n = P9631448548483529336.f1 (n - 3) := by
          have h := hf_period (n - 3) (by omega)
          rwa [show n - 3 + 3 = n by omega] at h
        have hfnZ : (P9631448548483529336.f1 n : ℤ) =
            (P9631448548483529336.f1 (n - 3) : ℤ) := by
          exact_mod_cast hfn
        rw [hn1, hB_step n hge,
          ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega)]
        linarith
  intro n
  rw [hmain n]
  simp only [A047290, Nat.add_sub_cancel]
