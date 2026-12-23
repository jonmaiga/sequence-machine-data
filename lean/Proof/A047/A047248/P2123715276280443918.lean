import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n-(n-1)/6]` -/
theorem A047248.P2123715276280443918.correct : A047248.P2123715276280443918.Spec := by
  intro n
  have ng0 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 0 0 = 0 := by decide
  have ng1 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 1 0 = 2 := by decide
  have ng2 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 2 0 = 1 := by decide
  have ng3 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 3 0 = 1 := by decide
  have ng4 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 4 0 = 1 := by decide
  have ng5 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 5 0 = 1 := by decide
  have dg1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have dg2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have dg3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
  have dg4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := by decide
  have dg5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := by decide
  have dg6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := by decide
  have hb0 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    exact ng0
  have hb1 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, ng1, dg1]
  have hb2 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, ng2, dg1, dg2]
  have hb3 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, ng3, dg1, dg2, dg3]
  have hb4 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, ng4, dg1, dg2, dg3, dg4]
  have hb5 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4, ng5, dg1, dg2, dg3, dg4, dg5]
  have hB : ∀ k : ℕ, SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k = (((6 * k + 4) / 5 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 6
      · interval_cases k <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5]
      · have hdivNat : (6 * (k - 1) + 4) / 5 + (6 * (k - 5) + 4) / 5 = (6 * k + 4) / 5 + (6 * (k - 6) + 4) / 5 := by
          obtain ⟨m, hm⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
          rw [hm]
          show (6 * (m + 5) + 4) / 5 + (6 * (m + 1) + 4) / 5 = (6 * (m + 6) + 4) / 5 + (6 * m + 4) / 5
          obtain ⟨t, r, hr, hmr⟩ : ∃ t r, r < 5 ∧ m = 5 * t + r := ⟨m / 5, m % 5, by omega, by omega⟩
          rw [hmr]
          interval_cases r <;> omega
        have ih1 := ih (k - 1) (by omega)
        have ih5 := ih (k - 5) (by omega)
        have ih6 := ih (k - 6) (by omega)
        have hlag := SequenceMachineLib.ogf_eq_lags [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k (by show 6 ≤ k; omega) (by show 7 ≤ k + 1; omega)
        have hlag2 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k = SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k - 1) + SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k - 5) - SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k - 6) := by
          rw [hlag]
          simp [Finset.sum_range_succ, dg1, dg2, dg3, dg4, dg5, dg6] <;> ring
        have hdivInt : (((6 * (k - 1) + 4) / 5 : ℕ) : ℤ) + (((6 * (k - 5) + 4) / 5 : ℕ) : ℤ) = (((6 * k + 4) / 5 : ℕ) : ℤ) + (((6 * (k - 6) + 4) / 5 : ℕ) : ℤ) := by exact_mod_cast hdivNat
        rw [hlag2, ih1, ih5, ih6]
        linear_combination hdivInt
  have hf : ∀ j : ℕ, P2123715276280443918.f1 j = (5 * (j : ℚ) + 1) / 6 := by
    intro j
    simp only [P2123715276280443918.f1, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hm_ge : 6 * n ≤ 5 * ((6 * n + 4) / 5) := by omega
  have hps : (n : ℚ) < P2123715276280443918.f1 ((6 * n + 4) / 5) := by
    rw [hf]
    have hc : ((6 * n : ℕ) : ℚ) ≤ ((5 * ((6 * n + 4) / 5) : ℕ) : ℚ) := by exact_mod_cast hm_ge
    push_cast at hc
    linarith
  have hp_not : ∀ j : ℕ, j < (6 * n + 4) / 5 → ¬ (n : ℚ) < P2123715276280443918.f1 j := by
    intro j hj h
    rw [hf j] at h
    have hc : ((6 * n : ℕ) : ℚ) < ((5 * j + 1 : ℕ) : ℚ) := by
      push_cast
      linarith
    have hNat : 6 * n < 5 * j + 1 := by exact_mod_cast hc
    omega
  have hcount_aux : ∀ k : ℕ, k ≤ (6 * n + 4) / 5 →
      Nat.count (fun j => (n : ℚ) < P2123715276280443918.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      rw [Nat.count_succ, ih (by omega)]
      have hknot : ¬ (n : ℚ) < P2123715276280443918.f1 k := hp_not k (by omega)
      simp [hknot]
  have hcount : Nat.count (fun j => (n : ℚ) < P2123715276280443918.f1 j) ((6 * n + 4) / 5) = 0 :=
    hcount_aux _ le_rfl
  have hnth : Nat.nth (fun j => (n : ℚ) < P2123715276280443918.f1 j) 0 = (6 * n + 4) / 5 := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P2123715276280443918.f1 j) hps
    rw [hcount] at h
    exact h
  unfold P2123715276280443918.a
  unfold A047248
  unfold A047248.P18055925771588462977.a
  simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth, Nat.add_sub_cancel]
  rw [hB n]
