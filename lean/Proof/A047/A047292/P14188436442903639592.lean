import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((2+2x+2x^2+x^3)/(1-x-x^3+x^4))` -/
theorem A047292.P14188436442903639592.correct : A047292.P14188436442903639592.Spec := by
  show ∀ n, P14188436442903639592.a n = A047292 (n + 1)
  have ha : ∀ k : ℕ, P14188436442903639592.a k =
      SequenceMachineLib.ogf [2, 2, 2, 1] [1, -1, 0, -1, 1] k := by
    intro k
    simp [P14188436442903639592.a]
  have hB : ∀ k : ℕ, A047292 (k + 1) = 2 * (k : ℤ) + 2 + ((k / 3 : ℕ) : ℤ) := by
    intro k
    have hdecomp : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
    have hkQ : (k : ℚ) = 3 * ((k / 3 : ℕ) : ℚ) + ((k % 3 : ℕ) : ℚ) := by
      have h2 : ((3 * (k / 3) + k % 3 : ℕ) : ℚ) = (k : ℚ) := by
        exact_mod_cast hdecomp
      push_cast at h2
      linarith
    have hr : ((k % 3 : ℕ) : ℚ) < 3 := by
      exact_mod_cast Nat.mod_lt k (by norm_num)
    have hr0 : (0 : ℚ) ≤ ((k % 3 : ℕ) : ℚ) := Nat.cast_nonneg _
    simp only [A047292, A047292.P3975331011880897353.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Int.cast_one]
    refine ⟨?_, ?_⟩ <;> linarith [hkQ, hr, hr0]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> rw [ha, SequenceMachineLib.ogf_apply] <;>
        simp only [← ha] <;> simp [Finset.sum_range_succ, List.getD, ih] <;>
        norm_num [A047292, A047292.P3975331011880897353.a]
    · have hL : P14188436442903639592.a n =
          P14188436442903639592.a (n - 1) + P14188436442903639592.a (n - 3) -
            P14188436442903639592.a (n - 4) := by
        simp only [P14188436442903639592.a, SequenceMachineLib.memo_apply]
        rw [SequenceMachineLib.ogf_eq_lags [2, 2, 2, 1] [1, -1, 0, -1, 1] n
          (by show 4 ≤ n; omega) (by show 5 ≤ n + 1; omega)]
        have hlen : ([1, -1, 0, -1, 1] : List ℤ).length - 1 = 4 := rfl
        rw [hlen]
        simp [Finset.sum_range_succ, List.getD] <;> ring
      rw [hL, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega),
        hB n, hB (n - 1), hB (n - 3), hB (n - 4)]
      omega
