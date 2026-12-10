import Prog.A028.A0280
import Mathlib.Tactic

open SequenceMachineLib

namespace A028034

theorem P16534116035022150400.correct : P16534116035022150400.Spec := by
  have hb : ∀ n, A016765 n = SequenceMachineLib.ogf [1] [1, -13, 54, -72] n := fun n => rfl
  have hc : ∀ n, A028034 n = SequenceMachineLib.ogf [1] [1, -22, 171, -558, 648] n := fun n => rfl
  have hb0 : A016765 0 = 1 := by
    simp [hb, SequenceMachineLib.ogf_zero, List.getD]
  have hb1 : A016765 1 = 13 := by
    rw [hb 1, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hb, hb0, List.getD]
  have hb2 : A016765 2 = 115 := by
    rw [hb 2, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hb, hb0, hb1, List.getD]
  have hb3 : A016765 3 = 865 := by
    rw [hb 3, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hb, hb0, hb1, hb2, List.getD]
  have hc0 : A028034 0 = 1 := by
    simp [hc, SequenceMachineLib.ogf_zero, List.getD]
  have hc1 : A028034 1 = 22 := by
    rw [hc 1, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hc, hc0, List.getD]
  have hc2 : A028034 2 = 313 := by
    rw [hc 2, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hc, hc0, hc1, List.getD]
  have hc3 : A028034 3 = 3682 := by
    rw [hc 3, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hc, hc0, hc1, hc2, List.getD]
  have hBlag : ∀ n, 3 ≤ n → A016765 n = 13 * A016765 (n - 1) - 54 * A016765 (n - 2) + 72 * A016765 (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [1] [1, -13, 54, -72] n (by simp; omega) (by simp; omega)
    rw [hb n, h]
    simp [Finset.sum_range_succ, ← hb, List.getD] <;> ring
  have hClag : ∀ n, 4 ≤ n → A028034 n = 22 * A028034 (n - 1) - 171 * A028034 (n - 2) + 558 * A028034 (n - 3) - 648 * A028034 (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [1] [1, -22, 171, -558, 648] n (by simp; omega) (by simp; omega)
    rw [hc n, h]
    simp [Finset.sum_range_succ, ← hc, List.getD] <;> ring
  have hprec : ∀ n, 1 ≤ n → P16534116035022150400.a n = A016765 n + 9 * P16534116035022150400.a (n - 1) := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have hlen : ([1] : List ℤ).length ≤ n := by simp; omega
    have hrec := @SequenceMachineLib.rec_of_le ℤ _ [1] (fun n a => A016765 n + 9 * a (n - 1)) n hlen
    dsimp only at hrec
    rw [if_pos hlt] at hrec
    exact hrec
  have hp0 : P16534116035022150400.a 0 = 1 := by
    have hlen : 0 < ([1] : List ℤ).length := by simp
    have hrec := @SequenceMachineLib.rec_of_lt ℤ _ [1] (fun n a => A016765 n + 9 * a (n - 1)) 0 hlen
    exact hrec
  have hkey : ∀ n, 1 ≤ n → A028034 n = A016765 n + 9 * A028034 (n - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hsmall : n ≤ 3
      · interval_cases n <;> simp [hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
      · have hn4 : 4 ≤ n := by omega
        have hC := hClag n hn4
        have hB := hBlag n (by omega)
        have ih1 := ih (n - 1) (by omega) (by omega)
        have ih2 := ih (n - 2) (by omega) (by omega)
        have ih3 := ih (n - 3) (by omega) (by omega)
        have e1 : n - 1 - 1 = n - 2 := by omega
        have e2 : n - 2 - 1 = n - 3 := by omega
        have e3 : n - 3 - 1 = n - 4 := by omega
        rw [e1] at ih1
        rw [e2] at ih2
        rw [e3] at ih3
        linarith
  show ∀ n, P16534116035022150400.a n = A028034 n
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [hp0, hc0]
    · have hn1 : 1 ≤ n := by omega
      rw [hprec n hn1, ih (n - 1) (by omega), hkey n hn1]

end A028034
