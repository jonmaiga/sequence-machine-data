import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[log2(gcd(4, n))+1]-2` -/
theorem A047380.P9351135398809227024.correct : A047380.P9351135398809227024.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, hlog2]
      norm_num
    have hgcd : ∀ k : ℕ, Nat.gcd 4 k = if 4 ∣ k then 4 else if 2 ∣ k then 2 else 1 := by
      intro k
      have hdvd4 : Nat.gcd 4 k ∣ 4 := Nat.gcd_dvd_left 4 k
      have hle : Nat.gcd 4 k ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
      have hpos : 0 < Nat.gcd 4 k := by
        apply Nat.pos_of_ne_zero
        intro h0
        have hleft := (Nat.gcd_eq_zero_iff.mp h0).1
        norm_num at hleft
      by_cases h4 : 4 ∣ k
      · rw [if_pos h4]
        exact Nat.gcd_eq_left h4
      · have hne4' : Nat.gcd 4 k ≠ 4 := by
          intro hg
          apply h4
          rw [← hg]
          exact Nat.gcd_dvd_right 4 k
        by_cases h2 : 2 ∣ k
        · rw [if_neg h4, if_pos h2]
          have hdvd2 : 2 ∣ Nat.gcd 4 k := Nat.dvd_gcd (by norm_num) h2
          have hne1 : Nat.gcd 4 k ≠ 1 := by
            intro hg
            rw [hg] at hdvd2
            norm_num at hdvd2
          have hne3 : Nat.gcd 4 k ≠ 3 := by
            intro hg
            rw [hg] at hdvd4
            norm_num at hdvd4
          omega
        · rw [if_neg h4, if_neg h2]
          have hne2 : Nat.gcd 4 k ≠ 2 := by
            intro hg
            apply h2
            rw [← hg]
            exact Nat.gcd_dvd_right 4 k
          have hne3 : Nat.gcd 4 k ≠ 3 := by
            intro hg
            rw [hg] at hdvd4
            norm_num at hdvd4
          omega
    have h_f : ∀ k : ℕ, P9351135398809227024.f1 k = if 4 ∣ k then 3 else if 2 ∣ k then 2 else 1 := by
      intro k
      simp only [P9351135398809227024.f1, SequenceMachineLib.memo_apply]
      rw [hgcd k]
      by_cases h4 : 4 ∣ k
      · rw [if_pos h4, if_pos h4]
        norm_num [hlog4]
      · by_cases h2 : 2 ∣ k
        · rw [if_neg h4, if_pos h2, if_neg h4, if_pos h2]
          norm_num [hlog2]
        · rw [if_neg h4, if_neg h2, if_neg h4, if_neg h2]
          simp
    have hr0 : A047380.P303040601324258645.a 0 = 1 := by
      simp only [A047380.P303040601324258645.a]
      rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
      simp
    have hr1 : A047380.P303040601324258645.a 1 = 2 := by
      simp only [A047380.P303040601324258645.a]
      rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
      simp
    have hr2 : A047380.P303040601324258645.a 2 = 4 := by
      simp only [A047380.P303040601324258645.a]
      rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
      simp
    have hr3 : A047380.P303040601324258645.a 3 = 5 := by
      simp only [A047380.P303040601324258645.a]
      rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
      simp
    have hr4 : A047380.P303040601324258645.a 4 = 8 := by
      simp only [A047380.P303040601324258645.a]
      rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
      simp
    have hA : ∀ k : ℕ, A047380 (k + 1) = A047380.P303040601324258645.a k := by
      intro k
      simp only [A047380, Nat.add_sub_cancel]
    have hstep_gen : ∀ k : ℕ, 1 ≤ k → P9351135398809227024.a k = P9351135398809227024.a (k - 1) + P9351135398809227024.f1 k := by
      intro k hk
      have hk1 : k - 1 + 1 = k := by omega
      simp only [P9351135398809227024.a, SequenceMachineLib.memo_apply]
      rw [show k + 1 = (k - 1 + 1) + 1 by omega, Finset.sum_range_succ, hk1]
      ring
    by_cases hn : n < 5
    · interval_cases n <;> simp [P9351135398809227024.a, Finset.sum_range_succ, h_f, A047380, hr0, hr1, hr2, hr3, hr4] <;> norm_num
    · have hn5 : 5 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have ih5 := ih (n - 5) (by omega)
      rw [hA (n - 1)] at ih1
      rw [hA (n - 4)] at ih4
      rw [hA (n - 5)] at ih5
      rw [hA n]
      have hrec : A047380.P303040601324258645.a n = A047380.P303040601324258645.a (n - 1) + A047380.P303040601324258645.a (n - 4) - A047380.P303040601324258645.a (n - 5) := by
        have hlen : ([1, 2, 4, 5, 8] : List ℤ).length ≤ n := by
          show 5 ≤ n
          omega
        simp only [A047380.P303040601324258645.a]
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        have h1 : n - 1 < n := by omega
        have h4 : n - 4 < n := by omega
        have h5 : n - 5 < n := by omega
        simp [h1, h4, h5]
      have hrecR : ((A047380.P303040601324258645.a n : ℤ) : ℝ) = ((A047380.P303040601324258645.a (n - 1) : ℤ) : ℝ) + ((A047380.P303040601324258645.a (n - 4) : ℤ) : ℝ) - ((A047380.P303040601324258645.a (n - 5) : ℤ) : ℝ) := by
        rw [hrec]
        simp only [Int.cast_add, Int.cast_sub]
      have hsn : P9351135398809227024.a n = P9351135398809227024.a (n - 1) + P9351135398809227024.f1 n := hstep_gen n (by omega)
      have hs4 : P9351135398809227024.a (n - 4) = P9351135398809227024.a (n - 5) + P9351135398809227024.f1 (n - 4) := by
        have h := hstep_gen (n - 4) (by omega)
        rw [show n - 4 - 1 = n - 5 by omega] at h
        exact h
      have e4 : (4 ∣ n) ↔ (4 ∣ n - 4) := by
        constructor
        · rintro ⟨t, ht⟩
          cases t with
          | zero => exfalso; omega
          | succ t => exact ⟨t, by omega⟩
        · rintro ⟨t, ht⟩
          exact ⟨t + 1, by omega⟩
      have e2 : (2 ∣ n) ↔ (2 ∣ n - 4) := by
        constructor
        · rintro ⟨t, ht⟩
          cases t with
          | zero => exfalso; omega
          | succ t =>
            cases t with
            | zero => exfalso; omega
            | succ t => exact ⟨t, by omega⟩
        · rintro ⟨t, ht⟩
          exact ⟨t + 2, by omega⟩
      have hfper : P9351135398809227024.f1 n = P9351135398809227024.f1 (n - 4) := by
        rw [h_f n, h_f (n - 4)]
        simp only [e4, e2]
      linarith [ih1, ih4, ih5, hsn, hs4, hfper, hrecR]
