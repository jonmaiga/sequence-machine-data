import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((1+3x+3x^2)/(1-x-x^2+x^3))` -/
theorem A047346.P12425687935554186690.correct : A047346.P12425687935554186690.Spec := by
  show ∀ n, P12425687935554186690.a n = A047346 (n + 1)
  have ha : ∀ k : ℕ, P12425687935554186690.a k =
      SequenceMachineLib.ogf [1, 3, 3] [1, -1, -1, 1] k := by
    intro k
    simp [P12425687935554186690.a]
  have hform : ∀ k : ℕ, A047346 (k + 1) = 3 * (k : ℤ) + 1 + ((k / 2 : ℕ) : ℤ) := by
    intro k
    simp only [A047346, A047346.P15338646507102872476.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hdiv : (t + t) / 2 = t := by omega
      rw [hdiv, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · have hdiv : (2 * t + 1) / 2 = t := by omega
      rw [hdiv, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> rw [ha, SequenceMachineLib.ogf_apply] <;> simp only [← ha] <;> simp [Finset.sum_range_succ, List.getD, ih] <;> norm_num [hform]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hL : P12425687935554186690.a (m + 3) =
          P12425687935554186690.a (m + 2) + P12425687935554186690.a (m + 1) - P12425687935554186690.a m := by
        simp only [P12425687935554186690.a, SequenceMachineLib.memo_apply]
        rw [SequenceMachineLib.ogf_eq_lags [1, 3, 3] [1, -1, -1, 1] (m + 3) (by show 3 ≤ m + 3; omega) (by show 4 ≤ m + 3 + 1; omega)]
        have hlen : ([1, -1, -1, 1] : List ℤ).length - 1 = 3 := rfl
        rw [hlen]
        simp [Finset.sum_range_succ, List.getD] <;> ring
      rw [hL, ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega), hform (m + 3), hform (m + 2), hform (m + 1), hform m]
      omega
