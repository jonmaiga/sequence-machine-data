import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047341(n+1)-1]` -/
theorem A047314.P2019021591095772652.correct : A047314.P2019021591095772652.Spec := by
  classical
  intro n
  have h341 : ∀ k : ℕ, A047341 (k + 1) =
      SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] k := by
    intro k
    simp [A047341, A047341.P14470691020083253190.a]
  have h314 : ∀ k : ℕ, A047314 (k + 1) =
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k := by
    intro k
    simp [A047314, A047314.P876396491960630630.a]
  have hb0 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 0 = 3 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 1 = 4 := by
    have h := SequenceMachineLib.ogf_succ [3, 1, 3] [1, -1, -1, 1] 0
    norm_num [Finset.sum_range_succ, hb0] at h
    exact h
  have hb2 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 2 = 10 := by
    have h := SequenceMachineLib.ogf_succ [3, 1, 3] [1, -1, -1, 1] 1
    norm_num [Finset.sum_range_succ, hb0, hb1] at h
    exact h
  have hb_rec : ∀ k : ℕ, 3 ≤ k →
      SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] k =
        SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (k - 1) +
        SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (k - 2) -
        SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (k - 3) := by
    intro k hk
    have h := SequenceMachineLib.ogf_eq_lags [3, 1, 3] [1, -1, -1, 1] k
      (by simp; omega) (by simp; omega)
    simp [Finset.sum_range_succ] at h
    linarith
  have hb_formula : ∀ k : ℕ,
      SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] k =
        ((3 + 7 * (k / 2) + (k % 2) : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> norm_num [hb0, hb1, hb2]
      · have hk3 : 3 ≤ k := by omega
        rw [hb_rec k hk3, ih (k - 1) (by omega), ih (k - 2) (by omega),
          ih (k - 3) (by omega)]
        push_cast
        omega
  have hf1 : ∀ j : ℕ, P2019021591095772652.f1 j =
      ((2 + 7 * (j / 2) + (j % 2) : ℕ) : ℤ) := by
    intro j
    simp only [P2019021591095772652.f1, SequenceMachineLib.memo_apply]
    rw [h341 j, hb_formula j]
    push_cast
    ring
  have hc0 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hc1 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    have h := SequenceMachineLib.ogf_succ [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0
    norm_num [Finset.sum_range_succ, hc0] at h
    exact h
  have hc2 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    have h := SequenceMachineLib.ogf_succ [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1
    norm_num [Finset.sum_range_succ, hc0, hc1] at h
    exact h
  have hc3 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    have h := SequenceMachineLib.ogf_succ [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2
    norm_num [Finset.sum_range_succ, hc0, hc1, hc2] at h
    exact h
  have hc4 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    have h := SequenceMachineLib.ogf_succ [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3
    norm_num [Finset.sum_range_succ, hc0, hc1, hc2, hc3] at h
    exact h
  have hc5 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    have h := SequenceMachineLib.ogf_succ [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4
    norm_num [Finset.sum_range_succ, hc0, hc1, hc2, hc3, hc4] at h
    exact h
  have hc_rec : ∀ k : ℕ, 6 ≤ k →
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k =
        SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k - 1) +
        SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k - 5) -
        SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k - 6) := by
    intro k hk
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 3, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] k (by simp; omega) (by simp; omega)
    simp [Finset.sum_range_succ] at h
    linarith
  have hc_formula : ∀ k : ℕ,
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k =
        ((k + 2 * ((k + 3) / 5) : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · interval_cases k <;> norm_num [hc0, hc1, hc2, hc3, hc4, hc5]
      · have hk6 : 6 ≤ k := by omega
        rw [hc_rec k hk6, ih (k - 1) (by omega), ih (k - 5) (by omega),
          ih (k - 6) (by omega)]
        push_cast
        omega
  have hmem2 : ∀ x : ℕ, x % 7 = 2 → ∃ j, P2019021591095772652.f1 j = (x : ℤ) := by
    intro x hx
    refine ⟨2 * (x / 7), ?_⟩
    rw [hf1]
    simp only [Nat.cast_inj]
    omega
  have hmem3 : ∀ x : ℕ, x % 7 = 3 → ∃ j, P2019021591095772652.f1 j = (x : ℤ) := by
    intro x hx
    refine ⟨2 * (x / 7) + 1, ?_⟩
    rw [hf1]
    simp only [Nat.cast_inj]
    omega
  have hP_iff : ∀ x : ℕ,
      (∀ j, P2019021591095772652.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 2 ∧ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := hmem2 x hx
        exact h j hj
      · intro hx
        obtain ⟨j, hj⟩ := hmem3 x hx
        exact h j hj
    · intro h j hj
      rw [hf1 j] at hj
      have he : 2 + 7 * (j / 2) + (j % 2) = x := by exact_mod_cast hj
      have hxd : x % 7 = 2 ∨ x % 7 = 3 := by omega
      rcases hxd with h2 | h3
      · exact h.1 h2
      · exact h.2 h3
  have hPg : ∀ m : ℕ, ∀ j : ℕ,
      P2019021591095772652.f1 j ≠ ((m + 2 * ((m + 3) / 5) : ℕ) : ℤ) := by
    intro m
    rw [hP_iff]
    omega
  have hcount_succ_pos : ∀ x : ℕ,
      (∀ j, P2019021591095772652.f1 j ≠ (x : ℤ)) →
      Nat.count (fun x => ∀ j, P2019021591095772652.f1 j ≠ (x : ℤ)) (x + 1) =
        Nat.count (fun x => ∀ j, P2019021591095772652.f1 j ≠ (x : ℤ)) x + 1 := by
    intro x hx
    rw [Nat.count_succ]
    simp [hx]
  have hcount_succ_neg : ∀ x : ℕ,
      ¬ (∀ j, P2019021591095772652.f1 j ≠ (x : ℤ)) →
      Nat.count (fun x => ∀ j, P2019021591095772652.f1 j ≠ (x : ℤ)) (x + 1) =
        Nat.count (fun x => ∀ j, P2019021591095772652.f1 j ≠ (x : ℤ)) x := by
    intro x hx
    rw [Nat.count_succ]
    simp [hx]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P2019021591095772652.f1 j ≠ (x : ℤ))
        (m + 2 * ((m + 3) / 5)) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hp0 : ∀ j, P2019021591095772652.f1 j ≠
          ((m + 2 * ((m + 3) / 5) : ℕ) : ℤ) := hPg m
      have hstep : (m + 1) + 2 * (((m + 1) + 3) / 5) =
            (m + 2 * ((m + 3) / 5)) + 1 ∨
          (m + 1) + 2 * (((m + 1) + 3) / 5) =
            (m + 2 * ((m + 3) / 5)) + 3 := by omega
      rcases hstep with hstep | hstep
      · rw [hstep, hcount_succ_pos _ hp0, ih]
      · have hnp1 : ¬ ∀ j : ℕ, P2019021591095772652.f1 j ≠
            (((m + 2 * ((m + 3) / 5)) + 1 : ℕ) : ℤ) := by
          rw [hP_iff]
          omega
        have hnp2 : ¬ ∀ j : ℕ, P2019021591095772652.f1 j ≠
            (((m + 2 * ((m + 3) / 5)) + 2 : ℕ) : ℤ) := by
          rw [hP_iff]
          omega
        have e3 : (m + 1) + 2 * (((m + 1) + 3) / 5) =
            ((m + 2 * ((m + 3) / 5)) + 2) + 1 := by omega
        have e2 : (m + 2 * ((m + 3) / 5)) + 2 =
            ((m + 2 * ((m + 3) / 5)) + 1) + 1 := by omega
        rw [e3, hcount_succ_neg _ hnp2, e2, hcount_succ_neg _ hnp1,
          hcount_succ_pos _ hp0, ih]
  have hnth : P2019021591095772652.a n = n + 2 * ((n + 3) / 5) := by
    have h2 : Nat.nth (fun x => ∀ j, P2019021591095772652.f1 j ≠ (x : ℤ))
        (Nat.count (fun x => ∀ j, P2019021591095772652.f1 j ≠ (x : ℤ))
          (n + 2 * ((n + 3) / 5))) = n + 2 * ((n + 3) / 5) :=
      Nat.nth_count (hPg n)
    rw [hcount n] at h2
    have h1 : P2019021591095772652.a n =
        Nat.nth (fun x => ∀ j, P2019021591095772652.f1 j ≠ (x : ℤ)) n := by
      simp [P2019021591095772652.a, SequenceMachineLib.nth_eq]
    rw [h1]
    exact h2
  rw [hnth, h314 n, hc_formula n]
