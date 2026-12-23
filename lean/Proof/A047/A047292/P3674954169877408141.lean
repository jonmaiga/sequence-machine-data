import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-3))]` with `a(0)=2, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047292.P3674954169877408141.correct : A047292.P3674954169877408141.Spec := by
  have hf_step : ∀ n : ℕ, 4 ≤ n →
      P3674954169877408141.f1 n = P3674954169877408141.f1 (n - 3) := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have hlen : ([2, 2, 2, 3] : List ℕ).length ≤ n := hn
    unfold P3674954169877408141.f1
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hlt]
  have hB_formula : ∀ k : ℕ,
      A047292.P3975331011880897353.a k =
        2 * (k : ℤ) + 2 + (k : ℤ) / 3 := by
    intro k
    have h1 : 3 * ((k : ℤ) / 3) ≤ (k : ℤ) := by omega
    have h2 : (k : ℤ) < 3 * (((k : ℤ) / 3) + 1) := by omega
    have h1q : ((3 * ((k : ℤ) / 3) : ℤ) : ℚ) ≤ ((k : ℤ) : ℚ) := by
      exact_mod_cast h1
    have h2q : ((k : ℤ) : ℚ) < ((3 * (((k : ℤ) / 3) + 1) : ℤ) : ℚ) := by
      exact_mod_cast h2
    push_cast at h1q h2q
    simp only [A047292.P3975331011880897353.a, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    constructor
    · push_cast
      linarith [h1q]
    · push_cast
      linarith [h2q]
  have hB_step : ∀ n : ℕ, 4 ≤ n →
      A047292.P3975331011880897353.a n =
        A047292.P3975331011880897353.a (n - 1) +
        A047292.P3975331011880897353.a (n - 3) -
        A047292.P3975331011880897353.a (n - 4) := by
    intro n hn
    rw [hB_formula n, hB_formula (n - 1), hB_formula (n - 3), hB_formula (n - 4)]
    have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have e3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have e4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    have hn_int : (4 : ℤ) ≤ (n : ℤ) := by omega
    rw [e1, e3, e4]
    omega
  have hsum_step : ∀ k : ℕ, 1 ≤ k →
      (P3674954169877408141.a k : ℤ) =
        (P3674954169877408141.a (k - 1) : ℤ) + (P3674954169877408141.f1 k : ℤ) := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    have hnat : P3674954169877408141.a k =
        P3674954169877408141.a (k - 1) + P3674954169877408141.f1 k := by
      simp only [P3674954169877408141.a, SequenceMachineLib.memo_apply, hk1]
      rw [Finset.sum_range_succ]
    rw [hnat]
    simp only [Nat.cast_add]
  have key : ∀ n : ℕ, (P3674954169877408141.a n : ℤ) =
      A047292.P3975331011880897353.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [hB_formula, P3674954169877408141.a, P3674954169877408141.f1, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt, Finset.sum_range_succ]
      · have hn4 : 4 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hs1 := hsum_step n (by omega)
        have hs3 := hsum_step (n - 3) (by omega)
        have e43 : n - 3 - 1 = n - 4 := by omega
        rw [e43] at hs3
        have hfc : (P3674954169877408141.f1 n : ℤ) =
            (P3674954169877408141.f1 (n - 3) : ℤ) := by
          rw [hf_step n hn4]
        linarith [hs1, hs3, hfc, ih1, ih3, ih4, hB_step n hn4]
  intro n
  rw [key n]
  simp [A047292]
