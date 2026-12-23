import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[log2(gcd(4, n+2))]+n` -/
theorem A047325.P17804198983239059243.correct : A047325.P17804198983239059243.Spec := by
  intro n
  have hgcd : ∀ m : ℕ, Nat.gcd 4 m = if 4 ∣ m then 4 else if 2 ∣ m then 2 else 1 := by
    intro m
    by_cases h4 : 4 ∣ m
    · rw [if_pos h4]
      exact Nat.gcd_eq_left h4
    · by_cases h2 : 2 ∣ m
      · rw [if_neg h4, if_pos h2]
        have hdvd4 : Nat.gcd 4 m ∣ 4 := Nat.gcd_dvd_left 4 m
        have hle : Nat.gcd 4 m ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
        have hpos : 0 < Nat.gcd 4 m := by
          apply Nat.pos_of_ne_zero
          intro h0
          have hleft := (Nat.gcd_eq_zero_iff.mp h0).1
          norm_num at hleft
        have h2g : 2 ∣ Nat.gcd 4 m := Nat.dvd_gcd (by norm_num) h2
        have hne4 : Nat.gcd 4 m ≠ 4 := by
          intro hg
          apply h4
          rw [← hg]
          exact Nat.gcd_dvd_right 4 m
        omega
      · rw [if_neg h4, if_neg h2]
        have hdvd4 : Nat.gcd 4 m ∣ 4 := Nat.gcd_dvd_left 4 m
        have hle : Nat.gcd 4 m ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
        have hpos : 0 < Nat.gcd 4 m := by
          apply Nat.pos_of_ne_zero
          intro h0
          have hleft := (Nat.gcd_eq_zero_iff.mp h0).1
          norm_num at hleft
        have hne2 : Nat.gcd 4 m ≠ 2 := by
          intro hg
          apply h2
          rw [← hg]
          exact Nat.gcd_dvd_right 4 m
        have hne3 : Nat.gcd 4 m ≠ 3 := by
          intro hg
          rw [hg] at hdvd4
          norm_num at hdvd4
        have hne4 : Nat.gcd 4 m ≠ 4 := by
          intro hg
          apply h4
          rw [← hg]
          exact Nat.gcd_dvd_right 4 m
        omega
  have hlog1 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    have hlogne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    unfold Real.logb
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    field_simp [hlogne]; ring
  have hlog : ∀ k : ℕ, Real.logb 2 (Nat.gcd 4 (k + 2) : ℝ) =
      if 4 ∣ k + 2 then 2 else if 2 ∣ k + 2 then 1 else 0 := by
    intro k
    rw [hgcd (k + 2)]
    by_cases h4 : 4 ∣ k + 2
    · simp [h4, hlog4]
    · by_cases h2 : 2 ∣ k + 2
      · simp [h4, h2, hlog1]
      · simp [h4, h2]
  have hf0 : A047325.P17804198983239059243.f1 0 = 1 := by
    simp only [A047325.P17804198983239059243.f1, SequenceMachineLib.memo_apply]
    rw [hlog 0]
    have h4 : ¬ (4 ∣ 0 + 2) := by norm_num
    have h2 : 2 ∣ 0 + 2 := by norm_num
    simp [h4, h2]
  have hf1 : A047325.P17804198983239059243.f1 1 = 0 := by
    simp only [A047325.P17804198983239059243.f1, SequenceMachineLib.memo_apply]
    rw [hlog 1]
    have h4 : ¬ (4 ∣ 1 + 2) := by norm_num
    have h2 : ¬ (2 ∣ 1 + 2) := by norm_num
    simp [h4, h2]
  have hf2 : A047325.P17804198983239059243.f1 2 = 2 := by
    simp only [A047325.P17804198983239059243.f1, SequenceMachineLib.memo_apply]
    rw [hlog 2]
    have h4 : 4 ∣ 2 + 2 := by norm_num
    simp [h4]
  have hf3 : A047325.P17804198983239059243.f1 3 = 0 := by
    simp only [A047325.P17804198983239059243.f1, SequenceMachineLib.memo_apply]
    rw [hlog 3]
    have h4 : ¬ (4 ∣ 3 + 2) := by norm_num
    have h2 : ¬ (2 ∣ 3 + 2) := by norm_num
    simp [h4, h2]
  have hf4 : A047325.P17804198983239059243.f1 4 = 1 := by
    simp only [A047325.P17804198983239059243.f1, SequenceMachineLib.memo_apply]
    rw [hlog 4]
    have h4 : ¬ (4 ∣ 4 + 2) := by norm_num
    have h2 : 2 ∣ 4 + 2 := by norm_num
    simp [h4, h2]
  have hA : ∀ k : ℕ, A047325 (k + 1) = A047325.P15002469086086084953.a k := by
    intro k
    simp [A047325]
  have hb0 : A047325.P15002469086086084953.a 0 = 1 := by
    simp only [A047325.P15002469086086084953.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb1 : A047325.P15002469086086084953.a 1 = 2 := by
    simp only [A047325.P15002469086086084953.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb2 : A047325.P15002469086086084953.a 2 = 5 := by
    simp only [A047325.P15002469086086084953.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb3 : A047325.P15002469086086084953.a 3 = 6 := by
    simp only [A047325.P15002469086086084953.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb4 : A047325.P15002469086086084953.a 4 = 8 := by
    simp only [A047325.P15002469086086084953.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hbrec : ∀ n : ℕ, 5 ≤ n →
      A047325.P15002469086086084953.a n =
        A047325.P15002469086086084953.a (n - 1) +
          A047325.P15002469086086084953.a (n - 4) -
            A047325.P15002469086086084953.a (n - 5) := by
    intro n hn
    have hlen : ([1, 2, 5, 6, 8] : List ℤ).length ≤ n := by simpa using hn
    simp only [A047325.P15002469086086084953.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    have h1 : n - 1 < n := by omega
    have h4n : n - 4 < n := by omega
    have h5n : n - 5 < n := by omega
    simp [h1, h4n, h5n]
  have hperiod : ∀ k : ℕ,
      A047325.P17804198983239059243.f1 (k + 4) =
        A047325.P17804198983239059243.f1 k := by
    intro k
    simp only [A047325.P17804198983239059243.f1, SequenceMachineLib.memo_apply]
    rw [hlog (k + 4), hlog k]
    have h4iff : (4 ∣ k + 4 + 2) ↔ (4 ∣ k + 2) := by omega
    have h2iff : (2 ∣ k + 4 + 2) ↔ (2 ∣ k + 2) := by omega
    simp only [h4iff, h2iff]
  have hstep : ∀ k : ℕ, 1 ≤ k →
      A047325.P17804198983239059243.a k =
        A047325.P17804198983239059243.a (k - 1) +
          A047325.P17804198983239059243.f1 k + 1 := by
    intro k hk
    simp only [A047325.P17804198983239059243.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ, show k - 1 + 1 = k by omega]
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hcast]
    ring
  have ha0 : A047325.P17804198983239059243.a 0 = 1 := by
    simp only [A047325.P17804198983239059243.a, SequenceMachineLib.memo_apply]
    rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one, hf0]
    norm_num
  have ha1 : A047325.P17804198983239059243.a 1 = 2 := by
    rw [hstep 1 (by norm_num), show (1 - 1 : ℕ) = 0 from rfl, ha0, hf1]
    norm_num
  have ha2 : A047325.P17804198983239059243.a 2 = 5 := by
    rw [hstep 2 (by norm_num), show (2 - 1 : ℕ) = 1 from rfl, ha1, hf2]
    norm_num
  have ha3 : A047325.P17804198983239059243.a 3 = 6 := by
    rw [hstep 3 (by norm_num), show (3 - 1 : ℕ) = 2 from rfl, ha2, hf3]
    norm_num
  have ha4 : A047325.P17804198983239059243.a 4 = 8 := by
    rw [hstep 4 (by norm_num), show (4 - 1 : ℕ) = 3 from rfl, ha3, hf4]
    norm_num
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 5
  · interval_cases n
    · rw [ha0, hA 0, hb0]
      norm_num
    · rw [ha1, hA 1, hb1]
      norm_num
    · rw [ha2, hA 2, hb2]
      norm_num
    · rw [ha3, hA 3, hb3]
      norm_num
    · rw [ha4, hA 4, hb4]
      norm_num
  · have hn5 : 5 ≤ n := by omega
    have ih1 := ih (n - 1) (by omega)
    have ih4 := ih (n - 4) (by omega)
    have ih5 := ih (n - 5) (by omega)
    rw [hA (n - 1)] at ih1
    rw [hA (n - 4)] at ih4
    rw [hA (n - 5)] at ih5
    rw [hA n, hbrec n hn5]
    simp only [Int.cast_add, Int.cast_sub]
    rw [← ih1, ← ih4, ← ih5]
    have hs1 := hstep n (by omega)
    have hs4 := hstep (n - 4) (by omega)
    rw [show n - 4 - 1 = n - 5 by omega] at hs4
    have hper : A047325.P17804198983239059243.f1 n =
        A047325.P17804198983239059243.f1 (n - 4) := by
      have h := hperiod (n - 4)
      rw [show n - 4 + 4 = n by omega] at h
      exact h
    linarith
