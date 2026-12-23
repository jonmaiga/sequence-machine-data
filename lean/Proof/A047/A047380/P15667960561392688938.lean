import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[log2(gcd(8, 2*n))]-2` -/
theorem A047380.P15667960561392688938.correct : A047380.P15667960561392688938.Spec := by
  intro n
  have hlogpow : ∀ k : ℕ, Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
    intro k
    have hne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [Real.logb, Real.log_pow]
    rw [div_eq_iff hne]
  have hv1 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hv4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, hlogpow 2]
    norm_num
  have hv8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, hlogpow 3]
    norm_num
  have hF0 : P15667960561392688938.f1 0 = 3 := by
    simp only [P15667960561392688938.f1, SequenceMachineLib.memo_apply]
    have hg : Nat.gcd 8 (2 * 0) = 8 := by norm_num
    rw [hg]
    simp only [Nat.cast_ofNat]
    exact hv8
  have hF1 : P15667960561392688938.f1 1 = 1 := by
    simp only [P15667960561392688938.f1, SequenceMachineLib.memo_apply]
    have hg : Nat.gcd 8 (2 * 1) = 2 := by norm_num
    rw [hg]
    simp only [Nat.cast_ofNat]
    exact hv1
  have hF2 : P15667960561392688938.f1 2 = 2 := by
    simp only [P15667960561392688938.f1, SequenceMachineLib.memo_apply]
    have hg : Nat.gcd 8 (2 * 2) = 4 := by norm_num
    rw [hg]
    simp only [Nat.cast_ofNat]
    exact hv4
  have hF3 : P15667960561392688938.f1 3 = 1 := by
    simp only [P15667960561392688938.f1, SequenceMachineLib.memo_apply]
    have hg : Nat.gcd 8 (2 * 3) = 2 := by norm_num
    rw [hg]
    simp only [Nat.cast_ofNat]
    exact hv1
  have hF4 : P15667960561392688938.f1 4 = 3 := by
    simp only [P15667960561392688938.f1, SequenceMachineLib.memo_apply]
    have hg : Nat.gcd 8 (2 * 4) = 8 := by norm_num
    rw [hg]
    simp only [Nat.cast_ofNat]
    exact hv8
  have hperiod : ∀ k : ℕ, P15667960561392688938.f1 (k + 4) = P15667960561392688938.f1 k := by
    intro k
    simp only [P15667960561392688938.f1, SequenceMachineLib.memo_apply]
    have hmod : (2 * k + 8) % 8 = (2 * k) % 8 := by omega
    have hg : Nat.gcd 8 (2 * k + 8) = Nat.gcd 8 (2 * k) := by
      rw [Nat.gcd_rec, hmod, ← Nat.gcd_rec]
    have hr : 2 * (k + 4) = 2 * k + 8 := by ring
    rw [hr, hg]
  have hsuccL : ∀ m : ℕ, P15667960561392688938.a (m + 1) = P15667960561392688938.a m + P15667960561392688938.f1 (m + 1) := by
    intro m
    simp only [P15667960561392688938.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    ring
  have hL0 : P15667960561392688938.a 0 = 1 := by
    simp only [P15667960561392688938.a, SequenceMachineLib.memo_apply]
    rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one, hF0]
    norm_num
  have hL1 : P15667960561392688938.a 1 = 2 := by
    show P15667960561392688938.a (0 + 1) = 2
    rw [hsuccL 0, hL0, show P15667960561392688938.f1 (0 + 1) = 1 from hF1]
    norm_num
  have hL2 : P15667960561392688938.a 2 = 4 := by
    show P15667960561392688938.a (1 + 1) = 4
    rw [hsuccL 1, hL1, show P15667960561392688938.f1 (1 + 1) = 2 from hF2]
    norm_num
  have hL3 : P15667960561392688938.a 3 = 5 := by
    show P15667960561392688938.a (2 + 1) = 5
    rw [hsuccL 2, hL2, show P15667960561392688938.f1 (2 + 1) = 1 from hF3]
    norm_num
  have hL4 : P15667960561392688938.a 4 = 8 := by
    show P15667960561392688938.a (3 + 1) = 8
    rw [hsuccL 3, hL3, show P15667960561392688938.f1 (3 + 1) = 3 from hF4]
    norm_num
  have hBeq : ∀ m : ℕ, A047380 (m + 1) = A047380.P303040601324258645.a m := by
    intro m
    simp only [A047380, Nat.add_sub_cancel]
  have hB0 : A047380.P303040601324258645.a 0 = 1 := by
    simp only [A047380.P303040601324258645.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hB1 : A047380.P303040601324258645.a 1 = 2 := by
    simp only [A047380.P303040601324258645.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hB2 : A047380.P303040601324258645.a 2 = 4 := by
    simp only [A047380.P303040601324258645.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hB3 : A047380.P303040601324258645.a 3 = 5 := by
    simp only [A047380.P303040601324258645.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hB4 : A047380.P303040601324258645.a 4 = 8 := by
    simp only [A047380.P303040601324258645.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hBrec : ∀ m : ℕ, 5 ≤ m → A047380.P303040601324258645.a m = A047380.P303040601324258645.a (m - 1) + A047380.P303040601324258645.a (m - 4) - A047380.P303040601324258645.a (m - 5) := by
    intro m hm
    have hlen : ([1, 2, 4, 5, 8] : List ℤ).length ≤ m := by simpa using hm
    have h1 : m - 1 < m := by omega
    have h4 : m - 4 < m := by omega
    have h5 : m - 5 < m := by omega
    simp only [A047380.P303040601324258645.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [h1, h4, h5]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 5
    · interval_cases n
      · rw [hBeq 0, hB0, hL0]
        norm_num
      · rw [hBeq 1, hB1, hL1]
        norm_num
      · rw [hBeq 2, hB2, hL2]
        norm_num
      · rw [hBeq 3, hB3, hL3]
        norm_num
      · rw [hBeq 4, hB4, hL4]
        norm_num
    · have hm5 : 5 ≤ n := by omega
      have ih1 : P15667960561392688938.a (n - 1) = (A047380.P303040601324258645.a (n - 1) : ℝ) := by
        have h := ih (n - 1) (by omega)
        rw [hBeq (n - 1)] at h
        exact h
      have ih4 : P15667960561392688938.a (n - 4) = (A047380.P303040601324258645.a (n - 4) : ℝ) := by
        have h := ih (n - 4) (by omega)
        rw [hBeq (n - 4)] at h
        exact h
      have ih5 : P15667960561392688938.a (n - 5) = (A047380.P303040601324258645.a (n - 5) : ℝ) := by
        have h := ih (n - 5) (by omega)
        rw [hBeq (n - 5)] at h
        exact h
      have hstep1 : P15667960561392688938.a n = P15667960561392688938.a (n - 1) + P15667960561392688938.f1 n := by
        have h := hsuccL (n - 1)
        rw [show n - 1 + 1 = n by omega] at h
        exact h
      have hstep4 : P15667960561392688938.a (n - 4) = P15667960561392688938.a (n - 5) + P15667960561392688938.f1 (n - 4) := by
        have h := hsuccL (n - 5)
        rw [show n - 5 + 1 = n - 4 by omega] at h
        exact h
      have hpern : P15667960561392688938.f1 n = P15667960561392688938.f1 (n - 4) := by
        have h := hperiod (n - 4)
        rw [show n - 4 + 4 = n by omega] at h
        exact h
      rw [hBeq n, hBrec n hm5]
      simp only [Int.cast_add, Int.cast_sub]
      rw [← ih1, ← ih4, ← ih5, hstep1, hpern]
      linarith
