import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(3*char[2*(n+1)])!]` -/
theorem A047353.P11397062946214611438.correct : A047353.P11397062946214611438.Spec := by
  classical
  have hf2 : ∀ j, P11397062946214611438.f2 j = 2 * (j + 1) := by
    intro j
    simp only [P11397062946214611438.f2, SequenceMachineLib.memo_apply]
  have hf1form : ∀ j, P11397062946214611438.f1 j =
      Nat.factorial (3 * (if ∃ k, P11397062946214611438.f2 k = j then 1 else 0)) := by
    intro j
    simp only [P11397062946214611438.f1, SequenceMachineLib.memo_apply]
  have hc0 : ¬ (∃ j, P11397062946214611438.f2 j = 0) := by
    rintro ⟨j, hj⟩
    rw [hf2 j] at hj
    omega
  have hc1 : ¬ (∃ j, P11397062946214611438.f2 j = 1) := by
    rintro ⟨j, hj⟩
    rw [hf2 j] at hj
    omega
  have hc2 : ∃ j, P11397062946214611438.f2 j = 2 := by
    refine ⟨0, ?_⟩
    rw [hf2 0]
  have hf10 : P11397062946214611438.f1 0 = 1 := by
    rw [hf1form 0, if_neg hc0]
    decide
  have hf11 : P11397062946214611438.f1 1 = 1 := by
    rw [hf1form 1, if_neg hc1]
    decide
  have hf12 : P11397062946214611438.f1 2 = 6 := by
    rw [hf1form 2, if_pos hc2]
    decide
  have hfper : ∀ n, 3 ≤ n → P11397062946214611438.f1 n =
      P11397062946214611438.f1 (n - 2) := by
    intro n hn
    have hiff : (∃ j, P11397062946214611438.f2 j = n) ↔
        (∃ j, P11397062946214611438.f2 j = n - 2) := by
      constructor
      · rintro ⟨j, hj⟩
        rw [hf2 j] at hj
        cases j with
        | zero => omega
        | succ k =>
          refine ⟨k, ?_⟩
          rw [hf2 k]
          omega
      · rintro ⟨j, hj⟩
        rw [hf2 j] at hj
        refine ⟨j + 1, ?_⟩
        rw [hf2 (j + 1)]
        omega
    by_cases hc : ∃ j, P11397062946214611438.f2 j = n
    · have hc2' := hiff.mp hc
      rw [hf1form n, hf1form (n - 2), if_pos hc, if_pos hc2']
    · have hc2' : ¬ (∃ j, P11397062946214611438.f2 j = n - 2) :=
        fun h => hc (hiff.mpr h)
      rw [hf1form n, hf1form (n - 2), if_neg hc, if_neg hc2']
  have ha_succ : ∀ k, P11397062946214611438.a (k + 1) =
      P11397062946214611438.a k + P11397062946214611438.f1 (k + 1) := by
    intro k
    simp only [P11397062946214611438.a, SequenceMachineLib.memo_apply]
    exact Finset.sum_range_succ _ _
  have ha0 : P11397062946214611438.a 0 = 1 := by
    simp only [P11397062946214611438.a, SequenceMachineLib.memo_apply,
      zero_add, Finset.sum_range_one, hf10]
  have ha1 : P11397062946214611438.a 1 = 2 := by
    have h := ha_succ 0
    simp only [zero_add] at h
    rw [ha0, hf11] at h
    omega
  have ha2 : P11397062946214611438.a 2 = 8 := by
    have h := ha_succ 1
    simp only [show (1 + 1 : ℕ) = 2 from rfl] at h
    rw [ha1, hf12] at h
    omega
  have hb0 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hb1 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_one, hb0,
      show ((1 : ℕ) - 0) = 1 from rfl,
      show ([1, 1, 5] : List ℤ).getD 1 0 = 1 from by decide,
      show ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 from by decide]
    norm_num
  have hb2 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 2 = 8 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1,
      show ((2 : ℕ) - 0) = 2 from rfl, show ((2 : ℕ) - 1) = 1 from rfl,
      show ([1, 1, 5] : List ℤ).getD 2 0 = 5 from by decide,
      show ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 from by decide,
      show ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 from by decide]
    norm_num
  have hblag : ∀ n, 3 ≤ n →
      SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] n =
        SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (n - 1) +
          SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (n - 2) -
            SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [1, 1, 5] [1, -1, -1, 1] n
      (by change 3 ≤ n; exact hn) (by change 4 ≤ n + 1; omega)
    rw [show ([1, -1, -1, 1] : List ℤ).length - 1 = 3 from rfl] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      show ((0 : ℕ) + 1) = 1 from rfl, show ((1 : ℕ) + 1) = 2 from rfl,
      show ((2 : ℕ) + 1) = 3 from rfl,
      show ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 from by decide,
      show ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 from by decide,
      show ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 from by decide] at h
    linarith [h]
  have key : ∀ n, (P11397062946214611438.a n : ℤ) =
      SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn3 : 3 ≤ n
      · have ha_rec : (P11397062946214611438.a n : ℤ) =
            (P11397062946214611438.a (n - 1) : ℤ) +
              (P11397062946214611438.a (n - 2) : ℤ) -
                (P11397062946214611438.a (n - 3) : ℤ) := by
          have h1 : P11397062946214611438.a n =
              P11397062946214611438.a (n - 1) + P11397062946214611438.f1 n := by
            have h := ha_succ (n - 1)
            rw [show n - 1 + 1 = n by omega] at h
            exact h
          have h2 : P11397062946214611438.a (n - 2) =
              P11397062946214611438.a (n - 3) + P11397062946214611438.f1 (n - 2) := by
            have h := ha_succ (n - 3)
            rw [show n - 3 + 1 = n - 2 by omega] at h
            exact h
          have h1z : (P11397062946214611438.a n : ℤ) =
              (P11397062946214611438.a (n - 1) : ℤ) +
                (P11397062946214611438.f1 n : ℤ) := by
            exact_mod_cast h1
          have h2z : (P11397062946214611438.a (n - 2) : ℤ) =
              (P11397062946214611438.a (n - 3) : ℤ) +
                (P11397062946214611438.f1 (n - 2) : ℤ) := by
            exact_mod_cast h2
          rw [hfper n hn3] at h1z
          linarith [h1z, h2z]
        have ih1 := ih (n - 1) (by omega)
        have ih2 := ih (n - 2) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have hb := hblag n hn3
        linarith [ha_rec, ih1, ih2, ih3, hb]
      · have hnlt : n < 3 := by omega
        interval_cases n
        · rw [ha0, hb0]
          norm_num
        · rw [ha1, hb1]
          norm_num
        · rw [ha2, hb2]
          norm_num
  intro n
  simp only [A047353, A047353.P5294967229745442520.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact key n
