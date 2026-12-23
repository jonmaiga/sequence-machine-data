import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[xor(2, char[2*(n+1)])]` -/
theorem A047211.P7391106678517484949.correct : A047211.P7391106678517484949.Spec := by
  intro n
  have hf1 : ∀ m, P7391106678517484949.f1 m =
      if m % 2 = 0 ∧ m ≠ 0 then 3 else 2 := by
    intro m
    have hex : (∃ j, P7391106678517484949.f2 j = m) ↔ (m % 2 = 0 ∧ m ≠ 0) := by
      constructor
      · rintro ⟨j, hj⟩
        simp only [P7391106678517484949.f2, SequenceMachineLib.memo_apply] at hj
        exact ⟨by omega, by omega⟩
      · intro h
        obtain ⟨hm0, hmne⟩ := h
        refine ⟨m / 2 - 1, ?_⟩
        simp only [P7391106678517484949.f2, SequenceMachineLib.memo_apply]
        omega
    simp only [P7391106678517484949.f1, SequenceMachineLib.memo_apply]
    by_cases h : m % 2 = 0 ∧ m ≠ 0
    · rw [if_pos (hex.mpr h), if_pos h]
      decide
    · rw [if_neg (fun hh => h (hex.mp hh)), if_neg h]
      decide
  have hA_nat : ∀ k, P7391106678517484949.a k = 2 * (k + 1) + k / 2 := by
    intro k
    induction k with
    | zero =>
        have hf0 : P7391106678517484949.f1 0 = 2 := by
          rw [hf1 0]
          simp
        have ha0 : P7391106678517484949.a 0 = 2 := by
          simp only [P7391106678517484949.a, SequenceMachineLib.memo_apply]
          simp [hf0]
        simp [ha0]
    | succ k ih =>
        have hsum : P7391106678517484949.a (k + 1) =
            P7391106678517484949.a k + P7391106678517484949.f1 (k + 1) := by
          have h1 : P7391106678517484949.a (k + 1) =
              ∑ j ∈ Finset.range (k + 1 + 1), P7391106678517484949.f1 j := by
            simp only [P7391106678517484949.a, SequenceMachineLib.memo_apply]
          have h2 : P7391106678517484949.a k =
              ∑ j ∈ Finset.range (k + 1), P7391106678517484949.f1 j := by
            simp only [P7391106678517484949.a, SequenceMachineLib.memo_apply]
          rw [h1, h2, Finset.sum_range_succ]
        by_cases hc : (k + 1) % 2 = 0
        · have hcond : (k + 1) % 2 = 0 ∧ k + 1 ≠ 0 := ⟨hc, by omega⟩
          have hf : P7391106678517484949.f1 (k + 1) = 3 := by
            rw [hf1 (k + 1), if_pos hcond]
          have hd : (k + 1) / 2 = k / 2 + 1 := by omega
          rw [hsum, ih, hf, hd]
          omega
        · have hcond : ¬ ((k + 1) % 2 = 0 ∧ k + 1 ≠ 0) := fun h => hc h.1
          have hf : P7391106678517484949.f1 (k + 1) = 2 := by
            rw [hf1 (k + 1), if_neg hcond]
          have hd : (k + 1) / 2 = k / 2 := by omega
          rw [hsum, ih, hf, hd]
          omega
  have hR : ∀ k, A047211 (k + 1) = ((2 * (k + 1) + k / 2 : ℕ) : ℤ) := by
    intro k
    obtain ⟨q, r, hr, hk⟩ : ∃ q r, r < 2 ∧ k = 2 * q + r := by
      refine ⟨k / 2, k % 2, by omega, by omega⟩
    subst hk
    have hdiv : (2 * q + r) / 2 = q := by omega
    have hsub : 2 * q + r + 1 - 1 = 2 * q + r := by omega
    have hrQ : (r : ℚ) < 2 := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    simp only [A047211, A047211.P10684365419196022645.a,
      SequenceMachineLib.memo_apply, hsub]
    rw [hdiv, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hA_nat n, hR n]
