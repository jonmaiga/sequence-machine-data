import Prog.A021.A0218
import Mathlib.Tactic

open SequenceMachineLib

namespace A021864

theorem P2806558897408662142.correct : P2806558897408662142.Spec := by
  have hBdef : ∀ n, A021864 n = SequenceMachineLib.ogf [1] [1, -21, 147, -379, 252] n := fun n => rfl
  have hCdef : ∀ n, A016223 n = SequenceMachineLib.ogf [1] [1, -12, 39, -28] n := fun n => rfl
  have hB0 : A021864 0 = 1 := by
    simp [hBdef, SequenceMachineLib.ogf_zero]
  have hC0 : A016223 0 = 1 := by
    simp [hCdef, SequenceMachineLib.ogf_zero]
  have hB1 : A021864 1 = 21 := by
    rw [hBdef 1, SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, SequenceMachineLib.ogf_zero, ← hBdef, hB0]
  have hC1 : A016223 1 = 12 := by
    rw [hCdef 1, SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, SequenceMachineLib.ogf_zero, ← hCdef, hC0]
  have hB2 : A021864 2 = 294 := by
    rw [hBdef 2, SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, SequenceMachineLib.ogf_zero, ← hBdef, hB0, hB1]
  have hC2 : A016223 2 = 105 := by
    rw [hCdef 2, SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, SequenceMachineLib.ogf_zero, ← hCdef, hC0, hC1]
  have hB3 : A021864 3 = 3466 := by
    rw [hBdef 3, SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, SequenceMachineLib.ogf_zero, ← hBdef, hB0, hB1, hB2]
  have hC3 : A016223 3 = 820 := by
    rw [hCdef 3, SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, SequenceMachineLib.ogf_zero, ← hCdef, hC0, hC1, hC2]
  have hBrec : ∀ n, 4 ≤ n → A021864 n = 21 * A021864 (n - 1) - 147 * A021864 (n - 2) + 379 * A021864 (n - 3) - 252 * A021864 (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags ([1] : List ℤ) [1, -21, 147, -379, 252] n (by simp; omega) (by simp; omega)
    simp only [← hBdef] at h
    simp [Finset.sum_range_succ] at h
    linarith
  have hCrec : ∀ n, 3 ≤ n → A016223 n = 12 * A016223 (n - 1) - 39 * A016223 (n - 2) + 28 * A016223 (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags ([1] : List ℤ) [1, -12, 39, -28] n (by simp; omega) (by simp; omega)
    simp only [← hCdef] at h
    simp [Finset.sum_range_succ] at h
    linarith
  have hBC : ∀ n, 1 ≤ n → A021864 n - 9 * A021864 (n - 1) = A016223 n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro hn
      by_cases hlt : n < 4
      · interval_cases n <;> norm_num [hB0, hB1, hB2, hB3, hC1, hC2, hC3]
      · have hn4 : 4 ≤ n := by omega
        have hBn := hBrec n hn4
        have hCn := hCrec n (by omega)
        have ih1 := IH (n - 1) (by omega) (by omega)
        have ih2 := IH (n - 2) (by omega) (by omega)
        have ih3 := IH (n - 3) (by omega) (by omega)
        rw [show n - 1 - 1 = n - 2 by omega] at ih1
        rw [show n - 2 - 1 = n - 3 by omega] at ih2
        rw [show n - 3 - 1 = n - 4 by omega] at ih3
        linear_combination hBn - hCn + 12 * ih1 - 39 * ih2 + 28 * ih3
  have hs0 : P2806558897408662142.a 0 = 1 := by
    unfold P2806558897408662142.a
    simp [SequenceMachineLib.rec_of_lt]
  have hs_step : ∀ n, 1 ≤ n → P2806558897408662142.a n = A016223 n + 9 * P2806558897408662142.a (n - 1) := by
    intro n hn
    unfold P2806558897408662142.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simp; omega)]
    show A016223 n + 9 * (if n - 1 < n then SequenceMachineLib.rec [1] (fun n a => A016223 n + 9 * a (n - 1)) (n - 1) else 0) = A016223 n + 9 * SequenceMachineLib.rec [1] (fun n a => A016223 n + 9 * a (n - 1)) (n - 1)
    rw [if_pos (show n - 1 < n by omega)]
  unfold P2806558897408662142.Spec
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [hs0, hB0]
    · have hn1 : 1 ≤ n := by omega
      rw [hs_step n hn1, IH (n - 1) (by omega)]
      have h := hBC n hn1
      linarith

end A021864
