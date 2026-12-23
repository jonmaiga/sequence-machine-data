import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[char[A047208(n+1)]]+n` -/
theorem A047302.P2610745195225446457.correct : A047302.P2610745195225446457.Spec := by
  have hc0 : A047208.P14497428806713299572.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) (n := 0) (by norm_num)
    simp only [A047208.P14497428806713299572.a, SequenceMachineLib.memo_apply]
    rw [h]
    simp
  have hc1 : A047208.P14497428806713299572.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) (n := 1) (by norm_num)
    simp only [A047208.P14497428806713299572.a, SequenceMachineLib.memo_apply]
    rw [h]
    simp
  have hc_step : ∀ n, 2 ≤ n → A047208.P14497428806713299572.a n =
      A047208.P14497428806713299572.a (n - 2) + 5 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) (n := n) (by simpa using hn)
    have hlt : n - 2 < n := by omega
    simp only [A047208.P14497428806713299572.a, SequenceMachineLib.memo_apply]
    rw [h]
    simp [hlt]
  have hc_form : ∀ k : ℕ, A047208.P14497428806713299572.a (2 * k) = 5 * k ∧
      A047208.P14497428806713299572.a (2 * k + 1) = 4 + 5 * k := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩ <;> simp [hc0, hc1]
    | succ k ih =>
      obtain ⟨h_even, h_odd⟩ := ih
      constructor
      · have hstep := hc_step (2 * k + 2) (by omega)
        have e1 : 2 * (k + 1) = 2 * k + 2 := by ring
        have e2 : 2 * k + 2 - 2 = 2 * k := by omega
        rw [e1, hstep, e2, h_even] <;> ring
      · have hstep := hc_step (2 * k + 3) (by omega)
        have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        have e2 : 2 * k + 3 - 2 = 2 * k + 1 := by omega
        rw [e1, hstep, e2, h_odd] <;> ring
  have hf2 : ∀ j : ℕ, P2610745195225446457.f2 j =
      (A047208.P14497428806713299572.a j : ℤ) := by
    intro j
    have hj : j + 1 - 1 = j := by omega
    simp only [P2610745195225446457.f2, SequenceMachineLib.memo_apply, A047208, hj]
  have hex : ∀ m : ℕ, (∃ j, P2610745195225446457.f2 j = (m : ℤ)) ↔ m % 5 = 0 ∨ m % 5 = 4 := by
    intro m
    constructor
    · rintro ⟨j, hj⟩
      rw [hf2 j] at hj
      have hj_nat : A047208.P14497428806713299572.a j = m := by exact_mod_cast hj
      obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, j = 2 * k ∨ j = 2 * k + 1 := by
        refine ⟨j / 2, ?_⟩
        omega
      · left
        have hcj : A047208.P14497428806713299572.a j = 5 * k := by
          rw [hk]
          exact (hc_form k).1
        omega
      · right
        have hcj : A047208.P14497428806713299572.a j = 4 + 5 * k := by
          rw [hk]
          exact (hc_form k).2
        omega
    · intro hm
      rcases hm with hm | hm
      · refine ⟨2 * (m / 5), ?_⟩
        have hm_eq : 5 * (m / 5) = m := by omega
        rw [hf2 (2 * (m / 5)), (hc_form (m / 5)).1, hm_eq]
      · refine ⟨2 * (m / 5) + 1, ?_⟩
        have hm_eq : 4 + 5 * (m / 5) = m := by omega
        rw [hf2 (2 * (m / 5) + 1), (hc_form (m / 5)).2, hm_eq]
  have hf1_eq : ∀ m : ℕ, P2610745195225446457.f1 m =
      if m % 5 = 0 ∨ m % 5 = 4 then 1 else 0 := by
    intro m
    by_cases hm : m % 5 = 0 ∨ m % 5 = 4
    · have hexm : ∃ j, P2610745195225446457.f2 j = (m : ℤ) := (hex m).mpr hm
      simp only [P2610745195225446457.f1, SequenceMachineLib.memo_apply]
      rw [if_pos hexm, if_pos hm]
    · have hnex : ¬ ∃ j, P2610745195225446457.f2 j = (m : ℤ) :=
        fun h => hm ((hex m).mp h)
      simp only [P2610745195225446457.f1, SequenceMachineLib.memo_apply]
      rw [if_neg hnex, if_neg hm]
  have hf1_periodic : ∀ m : ℕ, P2610745195225446457.f1 (m + 5) = P2610745195225446457.f1 m := by
    intro m
    rw [hf1_eq (m + 5), hf1_eq m, show (m + 5) % 5 = m % 5 by omega]
  have hf1_0 : P2610745195225446457.f1 0 = 1 := by simp [hf1_eq]
  have hf1_1 : P2610745195225446457.f1 1 = 0 := by simp [hf1_eq]
  have hf1_2 : P2610745195225446457.f1 2 = 0 := by simp [hf1_eq]
  have hf1_3 : P2610745195225446457.f1 3 = 0 := by simp [hf1_eq]
  have hf1_4 : P2610745195225446457.f1 4 = 1 := by simp [hf1_eq]
  have hf1_5 : P2610745195225446457.f1 5 = 1 := by simp [hf1_eq]
  have ha_def : ∀ n : ℕ, P2610745195225446457.a n =
      (∑ j ∈ Finset.range (n + 1), P2610745195225446457.f1 j) + n := by
    intro n
    simp only [P2610745195225446457.a, SequenceMachineLib.memo_apply]
  have ha_diff : ∀ n : ℕ, 1 ≤ n → (P2610745195225446457.a n : ℤ) =
      (P2610745195225446457.a (n - 1) : ℤ) + (P2610745195225446457.f1 n : ℤ) + 1 := by
    intro n hn
    have ha_nat : P2610745195225446457.a n =
        P2610745195225446457.a (n - 1) + P2610745195225446457.f1 n + 1 := by
      rw [ha_def n, ha_def (n - 1), show n - 1 + 1 = n by omega, Finset.sum_range_succ]
      omega
    exact_mod_cast ha_nat
  have ha_rec : ∀ n : ℕ, 6 ≤ n → (P2610745195225446457.a n : ℤ) =
      (P2610745195225446457.a (n - 1) : ℤ) + (P2610745195225446457.a (n - 5) : ℤ) -
        (P2610745195225446457.a (n - 6) : ℤ) := by
    intro n hn
    have d1 := ha_diff n (by omega)
    have d2 := ha_diff (n - 5) (by omega)
    rw [show n - 5 - 1 = n - 6 by omega] at d2
    have hper : P2610745195225446457.f1 n = P2610745195225446457.f1 (n - 5) := by
      have h := hf1_periodic (n - 5)
      rw [show n - 5 + 5 = n by omega] at h
      exact h
    have hperZ : (P2610745195225446457.f1 n : ℤ) = (P2610745195225446457.f1 (n - 5) : ℤ) := by
      exact_mod_cast hper
    linarith [d1, d2, hperZ]
  have ha0 : (P2610745195225446457.a 0 : ℤ) = 1 := by
    have hnat : P2610745195225446457.a 0 = 1 := by
      simp [ha_def 0, Finset.sum_range_succ, hf1_0]
    exact_mod_cast hnat
  have ha1 : (P2610745195225446457.a 1 : ℤ) = 2 := by
    have hnat : P2610745195225446457.a 1 = 2 := by
      simp [ha_def 1, Finset.sum_range_succ, hf1_0, hf1_1]
    exact_mod_cast hnat
  have ha2 : (P2610745195225446457.a 2 : ℤ) = 3 := by
    have hnat : P2610745195225446457.a 2 = 3 := by
      simp [ha_def 2, Finset.sum_range_succ, hf1_0, hf1_1, hf1_2]
    exact_mod_cast hnat
  have ha3 : (P2610745195225446457.a 3 : ℤ) = 4 := by
    have hnat : P2610745195225446457.a 3 = 4 := by
      simp [ha_def 3, Finset.sum_range_succ, hf1_0, hf1_1, hf1_2, hf1_3]
    exact_mod_cast hnat
  have ha4 : (P2610745195225446457.a 4 : ℤ) = 6 := by
    have hnat : P2610745195225446457.a 4 = 6 := by
      simp [ha_def 4, Finset.sum_range_succ, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4]
    exact_mod_cast hnat
  have ha5 : (P2610745195225446457.a 5 : ℤ) = 8 := by
    have hnat : P2610745195225446457.a 5 = 8 := by
      simp [ha_def 5, Finset.sum_range_succ, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, hf1_5]
    exact_mod_cast hnat
  have hd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have hd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have hd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
  have hd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := by decide
  have hd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := by decide
  have hd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := by decide
  have hn0 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 0 0 = 1 := by decide
  have hn1 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 1 0 = 1 := by decide
  have hn2 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 2 0 = 1 := by decide
  have hn3 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 3 0 = 1 := by decide
  have hn4 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 4 0 = 2 := by decide
  have hn5 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 5 0 = 1 := by decide
  have hBdef : ∀ n : ℕ, P12476542973897248559.a n =
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp only [P12476542973897248559.a, SequenceMachineLib.memo_apply]
  have hB0 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    exact hn0
  have hB1 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hB0, hn0, hn1, hn2, hn3, hn4, hn5, hd1, hd2, hd3, hd4, hd5, hd6]
  have hB2 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hB0, hB1, hn0, hn1, hn2, hn3, hn4, hn5, hd1, hd2, hd3, hd4, hd5, hd6]
  have hB3 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hB0, hB1, hB2, hn0, hn1, hn2, hn3, hn4, hn5, hd1, hd2, hd3, hd4, hd5, hd6]
  have hB4 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hB0, hB1, hB2, hB3, hn0, hn1, hn2, hn3, hn4, hn5, hd1, hd2, hd3, hd4, hd5, hd6]
  have hB5 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 8 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hB0, hB1, hB2, hB3, hB4, hn0, hn1, hn2, hn3, hn4, hn5, hd1, hd2, hd3, hd4, hd5, hd6]
  have hB_rec : ∀ n : ℕ, 6 ≤ n →
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n =
        SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
          SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
          SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have hlen1 : ([1, 1, 1, 1, 2, 1] : List ℤ).length ≤ n := by
      show 6 ≤ n
      exact hn
    have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 7 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ, hd1, hd2, hd3, hd4, hd5, hd6] <;> ring
  have hRHS : ∀ n : ℕ, A047302 (n + 1) =
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [A047302, hBdef]
  have key : ∀ n : ℕ, (P2610745195225446457.a n : ℤ) =
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 6
    · have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [ha0, ha1, ha2, ha3, ha4, ha5, hB0, hB1, hB2, hB3, hB4, hB5]
    · push_neg at hn
      have ih1 := IH (n - 1) (by omega)
      have ih5 := IH (n - 5) (by omega)
      have ih6 := IH (n - 6) (by omega)
      rw [ha_rec n hn, hB_rec n hn, ih1, ih5, ih6]
  intro n
  rw [hRHS n]
  exact key n
