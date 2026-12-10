import Prog.A021.A0218
import Mathlib.Tactic

open SequenceMachineLib

namespace A021834

theorem P16102567058353521750.correct : P16102567058353521750.Spec := by
  have hA21 : ∀ k : ℕ, A021834 k = SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] k := fun k => rfl
  have hA16 : ∀ k : ℕ, A016222 k = SequenceMachineLib.ogf [1] [1, -11, 34, -24] k := fun k => rfl
  have hb0 : SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero]
  have hu0 : SequenceMachineLib.ogf [1] [1, -11, 34, -24] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] 1 = 22 := by
    have h := SequenceMachineLib.ogf_apply [1] [1, -22, 155, -398, 264] 1
    norm_num [Finset.sum_range_succ, hb0] at h
    exact h
  have hb2 : SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] 2 = 329 := by
    have h := SequenceMachineLib.ogf_apply [1] [1, -22, 155, -398, 264] 2
    norm_num [Finset.sum_range_succ, hb0, hb1] at h
    exact h
  have hb3 : SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] 3 = 4226 := by
    have h := SequenceMachineLib.ogf_apply [1] [1, -22, 155, -398, 264] 3
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2] at h
    exact h
  have hu1 : SequenceMachineLib.ogf [1] [1, -11, 34, -24] 1 = 11 := by
    have h := SequenceMachineLib.ogf_apply [1] [1, -11, 34, -24] 1
    norm_num [Finset.sum_range_succ, hu0] at h
    exact h
  have hu2 : SequenceMachineLib.ogf [1] [1, -11, 34, -24] 2 = 87 := by
    have h := SequenceMachineLib.ogf_apply [1] [1, -11, 34, -24] 2
    norm_num [Finset.sum_range_succ, hu0, hu1] at h
    exact h
  have hu3 : SequenceMachineLib.ogf [1] [1, -11, 34, -24] 3 = 607 := by
    have h := SequenceMachineLib.ogf_apply [1] [1, -11, 34, -24] 3
    norm_num [Finset.sum_range_succ, hu0, hu1, hu2] at h
    exact h
  have hb_lag : ∀ n : ℕ, 4 ≤ n → SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] n = 22 * SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] (n - 1) - 155 * SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] (n - 2) + 398 * SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] (n - 3) - 264 * SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [1] [1, -22, 155, -398, 264] n (by simp; omega) (by simp; omega)
    norm_num [Finset.sum_range_succ] at h
    linarith [h]
  have hu_lag : ∀ n : ℕ, 3 ≤ n → SequenceMachineLib.ogf [1] [1, -11, 34, -24] n = 11 * SequenceMachineLib.ogf [1] [1, -11, 34, -24] (n - 1) - 34 * SequenceMachineLib.ogf [1] [1, -11, 34, -24] (n - 2) + 24 * SequenceMachineLib.ogf [1] [1, -11, 34, -24] (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [1] [1, -11, 34, -24] n (by simp; omega) (by simp; omega)
    norm_num [Finset.sum_range_succ] at h
    linarith [h]
  have hkey : ∀ n : ℕ, 1 ≤ n → SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] n = SequenceMachineLib.ogf [1] [1, -11, 34, -24] n + 11 * SequenceMachineLib.ogf [1] [1, -22, 155, -398, 264] (n - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hn4 : 4 ≤ n
      · have hb := hb_lag n hn4
        have hu := hu_lag n (by omega)
        have i1 := ih (n - 1) (by omega) (by omega)
        have i2 := ih (n - 2) (by omega) (by omega)
        have i3 := ih (n - 3) (by omega) (by omega)
        rw [show n - 1 - 1 = n - 2 by omega] at i1
        rw [show n - 2 - 1 = n - 3 by omega] at i2
        rw [show n - 3 - 1 = n - 4 by omega] at i3
        linarith [hb, hu, i1, i2, i3]
      · have hlt : n < 4 := by omega
        interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hu0, hu1, hu2, hu3]
  have ha0 : P16102567058353521750.a 0 = 1 := by
    unfold P16102567058353521750.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    rfl
  have ha_succ : ∀ n : ℕ, 1 ≤ n → P16102567058353521750.a n = A016222 n + 11 * P16102567058353521750.a (n - 1) := by
    intro n hn
    unfold P16102567058353521750.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simp; omega)]
    simp [show n - 1 < n by omega]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0
      rw [ha0, hA21 0]
      simp [SequenceMachineLib.ogf_zero]
    · have h1 := ha_succ n (by omega)
      rw [h1, ih (n - 1) (by omega)]
      simp only [hA21, hA16]
      exact (hkey n (by omega)).symm

end A021834
