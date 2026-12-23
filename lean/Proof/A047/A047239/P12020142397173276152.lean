import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(5, (n%2)^n)]` -/
theorem A047239.P12020142397173276152.correct : A047239.P12020142397173276152.Spec := by
  intro n
  have hf_odd : ∀ k : ℕ, k % 2 = 1 → P12020142397173276152.f1 k = 1 := by
    intro k hk
    simp [P12020142397173276152.f1, hk]
  have hf_even : ∀ k : ℕ, k ≠ 0 → k % 2 = 0 → P12020142397173276152.f1 k = 5 := by
    intro k hk0 hk
    simp [P12020142397173276152.f1, hk, zero_pow hk0]
  have hf0 : P12020142397173276152.f1 0 = 1 := by
    simp [P12020142397173276152.f1]
  have key : ∀ k : ℕ, ((∑ j ∈ Finset.range (k + 1), P12020142397173276152.f1 j : ℕ) : ℤ) =
      3 * (k : ℤ) - (-1) ^ (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [Finset.sum_range_succ, hf0]
      by_cases hk1 : k = 1
      · subst hk1
        have hf1 : P12020142397173276152.f1 1 = 1 := hf_odd 1 (by norm_num)
        simp [Finset.sum_range_succ, hf0, hf1]
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        have hm := ih m (by omega)
        have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
        have hpair : P12020142397173276152.f1 (m + 1) + P12020142397173276152.f1 (m + 2) = 6 := by
          cases hmod with
          | inl hm0 =>
            have h1 : (m + 1) % 2 = 1 := by omega
            have h2 : (m + 2) % 2 = 0 := by omega
            rw [hf_odd (m + 1) h1, hf_even (m + 2) (by omega) h2]
          | inr hm1 =>
            have h1 : (m + 1) % 2 = 0 := by omega
            have h2 : (m + 2) % 2 = 1 := by omega
            rw [hf_even (m + 1) (by omega) h1, hf_odd (m + 2) h2]
        have hpairZ : (P12020142397173276152.f1 (m + 1) : ℤ) +
            (P12020142397173276152.f1 (m + 2) : ℤ) = 6 := by
          exact_mod_cast hpair
        have hsum : (∑ j ∈ Finset.range (m + 2 + 1), P12020142397173276152.f1 j) =
            (∑ j ∈ Finset.range (m + 1), P12020142397173276152.f1 j) +
              P12020142397173276152.f1 (m + 1) + P12020142397173276152.f1 (m + 2) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hpow : (-1 : ℤ) ^ (m + 2 + 1) = (-1) ^ (m + 1) := by
          have hexp : m + 2 + 1 = (m + 1) + 2 := by ring
          rw [hexp, pow_add]
          norm_num
        rw [hsum, hpow]
        push_cast at hm
        push_cast
        linarith [hm, hpairZ]
  have hk := key n
  simp only [P12020142397173276152.a, A047239,
    A047239.P15037001494177029940.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  simpa using hk
