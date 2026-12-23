import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val(n^4+3, 7)]` -/
theorem A047326.P240423216670549604.correct : A047326.P240423216670549604.Spec := by
  have hv : ∀ j : ℕ, SequenceMachineLib.valuation (j ^ 4 + 3) 7 = 0 ↔ ¬ 7 ∣ (j ^ 4 + 3) := by
    intro j
    unfold SequenceMachineLib.valuation
    split_ifs with h
    · constructor
      · intro hh
        simp at hh
      · intro hh
        exact absurd h.2.2 hh
    · constructor
      · intro _ hdvd
        exact h ⟨by norm_num, by omega, hdvd⟩
      · intro _
        rfl
  have hkey : ∀ r : ℕ, r < 7 → (((r ^ 4 + 3) % 7 = 0) ↔ r = 3 ∨ r = 4) := by
    intro r hr
    interval_cases r <;> decide
  have hmod : ∀ j : ℕ, (j ^ 4 + 3) % 7 = ((j % 7) ^ 4 + 3) % 7 := by
    intro j
    have h1 : j ≡ j % 7 [MOD 7] := (Nat.mod_modEq j 7).symm
    have h2 := (h1.pow 4).add_right 3
    exact h2
  have hdiv : ∀ j : ℕ, 7 ∣ (j ^ 4 + 3) ↔ j % 7 = 3 ∨ j % 7 = 4 := by
    intro j
    have hdvdiff : (7 ∣ (j ^ 4 + 3)) ↔ (j ^ 4 + 3) % 7 = 0 := by omega
    rw [hdvdiff, hmod j]
    exact hkey (j % 7) (Nat.mod_lt _ (by norm_num))
  have hp_iff : ∀ j : ℕ, P240423216670549604.f1 j = P240423216670549604.f2 j ↔ j % 7 ≠ 3 ∧ j % 7 ≠ 4 := by
    intro j
    have hvj := hv j
    have hdj := hdiv j
    simp only [P240423216670549604.f1, P240423216670549604.f2, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hndvd : ¬ 7 ∣ (j ^ 4 + 3) := hvj.mp h.symm
      rw [hdj] at hndvd
      exact ⟨fun hr => hndvd (Or.inl hr), fun hr => hndvd (Or.inr hr)⟩
    · intro h
      have hndvd : ¬ 7 ∣ (j ^ 4 + 3) := by
        rw [hdj]
        exact not_or.mpr h
      exact (hvj.mpr hndvd).symm
  have hp_b : ∀ n : ℕ, (fun j => P240423216670549604.f1 j = P240423216670549604.f2 j) (n + 2 * ((n + 2) / 5)) := by
    intro n
    show P240423216670549604.f1 (n + 2 * ((n + 2) / 5)) = P240423216670549604.f2 (n + 2 * ((n + 2) / 5))
    rw [hp_iff]
    omega
  have hcount : ∀ n : ℕ, Nat.count (fun j => P240423216670549604.f1 j = P240423216670549604.f2 j) (n + 2 * ((n + 2) / 5)) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hcase : (n + 2) % 5 = 4
      · have hb : (n + 1) + 2 * (((n + 1) + 2) / 5) = (n + 2 * ((n + 2) / 5)) + 3 := by omega
        have hmid1 : ¬ (fun j => P240423216670549604.f1 j = P240423216670549604.f2 j) ((n + 2 * ((n + 2) / 5)) + 1) := by
          show ¬ P240423216670549604.f1 ((n + 2 * ((n + 2) / 5)) + 1) = P240423216670549604.f2 ((n + 2 * ((n + 2) / 5)) + 1)
          rw [hp_iff]
          omega
        have hmid2 : ¬ (fun j => P240423216670549604.f1 j = P240423216670549604.f2 j) (((n + 2 * ((n + 2) / 5)) + 1) + 1) := by
          show ¬ P240423216670549604.f1 (((n + 2 * ((n + 2) / 5)) + 1) + 1) = P240423216670549604.f2 (((n + 2 * ((n + 2) / 5)) + 1) + 1)
          rw [hp_iff]
          omega
        have e3 : (n + 2 * ((n + 2) / 5)) + 3 = ((n + 2 * ((n + 2) / 5)) + 2) + 1 := by omega
        have e2 : (n + 2 * ((n + 2) / 5)) + 2 = ((n + 2 * ((n + 2) / 5)) + 1) + 1 := by omega
        rw [hb, e3, Nat.count_succ, e2, Nat.count_succ, Nat.count_succ, ih]
        simp [hmid1, hmid2, hp_b n]
      · have hb : (n + 1) + 2 * (((n + 1) + 2) / 5) = (n + 2 * ((n + 2) / 5)) + 1 := by omega
        rw [hb, Nat.count_succ, ih]
        simp [hp_b n]
  have hnth : ∀ n : ℕ, SequenceMachineLib.nth (fun j => P240423216670549604.f1 j = P240423216670549604.f2 j) n = n + 2 * ((n + 2) / 5) := by
    intro n
    have hnc : Nat.nth (fun j => P240423216670549604.f1 j = P240423216670549604.f2 j) (Nat.count (fun j => P240423216670549604.f1 j = P240423216670549604.f2 j) (n + 2 * ((n + 2) / 5))) = n + 2 * ((n + 2) / 5) := Nat.nth_count (hp_b n)
    rw [hcount n] at hnc
    rw [SequenceMachineLib.nth_eq]
    exact hnc
  have hA0 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hA1 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [hA0]
    decide
  have hA2 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [hA0, hA1]
    decide
  have hA3 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [hA0, hA1, hA2]
    decide
  have hA4 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [hA0, hA1, hA2, hA3]
    decide
  have hA5 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [hA0, hA1, hA2, hA3, hA4]
    decide
  have hmain : ∀ n : ℕ, ((n + 2 * ((n + 2) / 5) : ℕ) : ℤ) = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> norm_num [hA0, hA1, hA2, hA3, hA4, hA5]
      · push_neg at hn
        have hrec : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
          have hdlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
          have h76 : (7 - 1 : ℕ) = 6 := rfl
          have hi0 : (0 + 1 : ℕ) = 1 := rfl
          have hi1 : (1 + 1 : ℕ) = 2 := rfl
          have hi2 : (2 + 1 : ℕ) = 3 := rfl
          have hi3 : (3 + 1 : ℕ) = 4 := rfl
          have hi4 : (4 + 1 : ℕ) = 5 := rfl
          have hi5 : (5 + 1 : ℕ) = 6 := rfl
          have hd1a : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (0 + 1) 0 = -1 := rfl
          have hd2a : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (1 + 1) 0 = 0 := rfl
          have hd3a : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (2 + 1) 0 = 0 := rfl
          have hd4a : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (3 + 1) 0 = 0 := rfl
          have hd5a : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (4 + 1) 0 = -1 := rfl
          have hd6a : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (5 + 1) 0 = 1 := rfl
          have hd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
          have hd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
          have hd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
          have hd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
          have hd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
          have hd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
          have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by show 6 ≤ n; omega) (by show 7 ≤ n + 1; omega)
          simp only [hdlen, h76, Finset.sum_range_succ, Finset.sum_range_zero, hi0, hi1, hi2, hi3, hi4, hi5, hd1a, hd2a, hd3a, hd4a, hd5a, hd6a, hd1, hd2, hd3, hd4, hd5, hd6] at h
          norm_num at h
          linarith [h]
        have hB : (n + 2 * ((n + 2) / 5)) + ((n - 6) + 2 * (((n - 6) + 2) / 5)) = ((n - 1) + 2 * (((n - 1) + 2) / 5)) + ((n - 5) + 2 * (((n - 5) + 2) / 5)) := by omega
        have hBz : ((n + 2 * ((n + 2) / 5) : ℕ) : ℤ) + (((n - 6) + 2 * (((n - 6) + 2) / 5) : ℕ) : ℤ) = (((n - 1) + 2 * (((n - 1) + 2) / 5) : ℕ) : ℤ) + (((n - 5) + 2 * (((n - 5) + 2) / 5) : ℕ) : ℤ) := by
          exact_mod_cast hB
        rw [hrec, ← ih (n - 1) (by omega), ← ih (n - 5) (by omega), ← ih (n - 6) (by omega)]
        linarith [hBz]
  intro n
  have ha : P240423216670549604.a n = SequenceMachineLib.nth (fun j => P240423216670549604.f1 j = P240423216670549604.f2 j) n := by
    simp [P240423216670549604.a]
  rw [ha, hnth n]
  simp only [A047326, A047326.P10885686397017012037.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact hmain n
