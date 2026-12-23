import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((1+2x+2x^2+2x^3)/(1-x-x^3+x^4))` -/
theorem A047391.P8399495644537485810.correct : A047391.P8399495644537485810.Spec := by
  show ∀ n, P8399495644537485810.a n = A047391 (n + 1)
  have ha : ∀ k : ℕ, P8399495644537485810.a k =
      SequenceMachineLib.ogf [1, 2, 2, 2] [1, -1, 0, -1, 1] k := by
    intro k
    simp [P8399495644537485810.a]
  have hA : ∀ k : ℕ, A047391 (k + 1) =
      (k : ℤ) + ⌊(((4 * ((k : ℤ) + 1) : ℤ) - 1 : ℚ) / 3)⌋ := by
    intro k
    simp [A047391, A047391.P4342711291905320168.a]
  have hfloor : ∀ y : ℚ, ⌊y + 4⌋ = ⌊y⌋ + 4 := by
    intro y
    have e : y + 4 = ((y + 1) + 1) + 1 + 1 := by ring
    rw [e, Int.floor_add_one, Int.floor_add_one, Int.floor_add_one, Int.floor_add_one]
    ring
  have hshift : ∀ k : ℕ, 3 ≤ k → A047391 (k + 1) = A047391 ((k - 3) + 1) + 7 := by
    intro k hk
    have hk3z : (((k - 3 : ℕ) : ℤ)) = (k : ℤ) - 3 := by omega
    rw [hA k, hA (k - 3), hk3z]
    have harg : (((4 * ((k : ℤ) + 1) : ℤ) - 1 : ℚ) / 3) =
        (((4 * (((k : ℤ) - 3) + 1) : ℤ) - 1 : ℚ) / 3) + 4 := by
      push_cast
      ring
    rw [harg, hfloor]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> rw [ha, SequenceMachineLib.ogf_apply] <;> simp only [← ha] <;> simp [Finset.sum_range_succ, List.getD, ih] <;> norm_num [A047391, A047391.P4342711291905320168.a]
    · have hL : P8399495644537485810.a n =
          P8399495644537485810.a (n - 1) + P8399495644537485810.a (n - 3) -
            P8399495644537485810.a (n - 4) := by
        simp only [P8399495644537485810.a, SequenceMachineLib.memo_apply]
        rw [SequenceMachineLib.ogf_eq_lags [1, 2, 2, 2] [1, -1, 0, -1, 1] n (by show 4 ≤ n; omega) (by show 5 ≤ n + 1; omega)]
        have hlen : ([1, -1, 0, -1, 1] : List ℤ).length - 1 = 4 := rfl
        rw [hlen]
        simp [Finset.sum_range_succ, List.getD] <;> ring
      rw [hL, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
      have hs1 := hshift n (by omega)
      have hs2 := hshift (n - 1) (by omega)
      have e : n - 1 - 3 = n - 4 := by omega
      rw [e] at hs2
      rw [hs1, hs2]
      ring
