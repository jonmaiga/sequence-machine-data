import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(3-A047341(n+1))` -/
theorem A047274.P17521069702560182793.correct : A047274.P17521069702560182793.Spec := by
  intro n
  simp only [A047274.P17521069702560182793.a, A047274, A047341, A047341.P14470691020083253190.a, A047274.P7752692210425031981.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hnum0 : ([3, 1, 3] : List ℤ).getD 0 0 = 3 := rfl
  have hnum1 : ([3, 1, 3] : List ℤ).getD 1 0 = 1 := rfl
  have hnum2 : ([3, 1, 3] : List ℤ).getD 2 0 = 3 := rfl
  have hden1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hden2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := rfl
  have hden3 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := rfl
  have hb0 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 0 = 3 := by
    rw [SequenceMachineLib.ogf_zero]
    exact hnum0
  have hb1 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 1 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, SequenceMachineLib.ogf_zero, hnum0, hnum1, hden1]
  have hb2 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 2 = 10 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, SequenceMachineLib.ogf_zero, hnum0, hnum2, hden1, hden2, hb1]
  have hBrec : ∀ n, 3 ≤ n → SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] n = SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (n - 1) + SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (n - 2) - SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [3, 1, 3] [1, -1, -1, 1] n (by simpa using hn) (by simp; omega)
    rw [h]
    simp [Finset.sum_range_succ, hden1, hden2, hden3] <;> ring
  have hb3 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 3 = 11 := by
    have h := hBrec 3 (by norm_num)
    norm_num [hb0, hb1, hb2] at h
    exact h
  have hr0 : SequenceMachineLib.rec [0] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (show (0 : ℕ) < [0].length by decide)
    simpa using h
  have hRrec : ∀ m, 1 ≤ m → SequenceMachineLib.rec [0] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) m = (7 * (m + 1) : ℤ) - SequenceMachineLib.rec [0] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (m - 1) - 13 := by
    intro m hm
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hm)]
    have hm1 : m - 1 < m := by omega
    simp [hm1]
  set B : ℕ → ℤ := SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] with hBdef
  set R : ℕ → ℤ := SequenceMachineLib.rec [0] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) with hRdef
  have hR1 : R 1 = 1 := by
    rw [hRrec 1 (by norm_num)]
    norm_num [hr0]
  have hPairB : ∀ k, B (2 * k) = 7 * (k : ℤ) + 3 ∧ B (2 * k + 1) = 7 * (k : ℤ) + 4 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    by_cases hk : k ≤ 1
    · interval_cases k
      · constructor <;> norm_num [hb0, hb1]
      · constructor <;> norm_num [hb2, hb3]
    · have hk2 : 2 ≤ k := by omega
      have IH1 := IH (k - 1) (by omega)
      have IH2 := IH (k - 2) (by omega)
      have c1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have c2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      have heven : B (2 * k) = 7 * (k : ℤ) + 3 := by
        rw [hBrec (2 * k) (by omega)]
        have e1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
        have e2 : 2 * k - 2 = 2 * (k - 1) := by omega
        have e3 : 2 * k - 3 = 2 * (k - 2) + 1 := by omega
        rw [e1, e2, e3, IH1.2, IH1.1, IH2.2, c1, c2]
        ring
      have hodd : B (2 * k + 1) = 7 * (k : ℤ) + 4 := by
        rw [hBrec (2 * k + 1) (by omega)]
        have e1 : 2 * k + 1 - 1 = 2 * k := by omega
        have e2 : 2 * k + 1 - 2 = 2 * (k - 1) + 1 := by omega
        have e3 : 2 * k + 1 - 3 = 2 * (k - 1) := by omega
        rw [e1, e2, e3, heven, IH1.2, IH1.1, c1]
        ring
      exact ⟨heven, hodd⟩
  have hPairR : ∀ k, R (2 * k) = 7 * (k : ℤ) ∧ R (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero => constructor <;> norm_num [hr0, hR1]
    | succ k ih =>
      have heven : R (2 * (k + 1)) = 7 * ((k + 1 : ℕ) : ℤ) := by
        rw [hRrec (2 * (k + 1)) (by omega)]
        have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [e, ih.2]
        push_cast
        ring
      have hodd : R (2 * (k + 1) + 1) = 7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        rw [hRrec (2 * (k + 1) + 1) (by omega)]
        have e : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        rw [e, heven]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [← two_mul k, (hPairB k).1, (hPairR k).1]
    rw [show (3 : ℤ) - (7 * (k : ℤ) + 3) = -(7 * (k : ℤ)) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  · subst hk
    rw [(hPairB k).2, (hPairR k).2]
    rw [show (3 : ℤ) - (7 * (k : ℤ) + 4) = -(7 * (k : ℤ) + 1) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
