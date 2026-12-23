import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(sqrt(and(3, n)))]+n` -/
theorem A047293.P17423413783279056852.correct : A047293.P17423413783279056852.Spec := by
  intro n
  have hf1 : ∀ j : ℕ, P17423413783279056852.f1 j =
      if j % 4 = 0 then 0 else 1 := by
    intro j
    have hland : Nat.land 3 j = j % 4 := by
      first
        | omega
        | (have h := Nat.and_two_pow_sub_one_eq_mod j 2
           norm_num at h
           omega)
        | (have h := Nat.and_two_pow_sub_one_eq_mod j 2
           norm_num at h
           have hc : Nat.land 3 j = Nat.land j 3 := Nat.land_comm 3 j
           rw [hc]
           exact h)
    have hmod : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by
      have hlt := Nat.mod_lt j (show 0 < 4 by norm_num)
      omega
    simp only [P17423413783279056852.f1, SequenceMachineLib.memo_apply, hland]
    rcases hmod with h | h | h | h <;> rw [h] <;>
      (first | decide | norm_num | simp)
  have hleft : ∀ m : ℕ, P17423413783279056852.a m = 2 * m - m / 4 := by
    intro m
    induction m with
    | zero =>
        simp [P17423413783279056852.a, SequenceMachineLib.memo_apply, hf1]
    | succ k ih =>
        have ha : P17423413783279056852.a (k + 1) =
            P17423413783279056852.a k + P17423413783279056852.f1 (k + 1) + 1 := by
          simp only [P17423413783279056852.a, SequenceMachineLib.memo_apply,
            Finset.sum_range_succ]
          ring
        rw [ha, ih, hf1 (k + 1)]
        by_cases hc : (k + 1) % 4 = 0
        · rw [if_pos hc]
          omega
        · rw [if_neg hc]
          omega
  have hright : ∀ m : ℕ, ⌊(⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ =
      (((7 * m + 3) / 2 / 2 : ℕ) : ℤ) := by
    intro m
    set q := (7 * m + 3) / 2 with hq
    set r := q / 2 with hr
    have hq1 : 7 * m + 2 ≤ 2 * q := by rw [hq]; omega
    have hq2 : 2 * q ≤ 7 * m + 3 := by rw [hq]; omega
    have hr1 : 2 * r ≤ q := by rw [hr]; omega
    have hr2 : q ≤ 2 * r + 1 := by rw [hr]; omega
    have hc1 : 7 * (m : ℚ) + 2 ≤ 2 * (q : ℚ) := by exact_mod_cast hq1
    have hc2 : 2 * (q : ℚ) ≤ 7 * (m : ℚ) + 3 := by exact_mod_cast hq2
    have hc3 : 2 * (r : ℚ) ≤ (q : ℚ) := by exact_mod_cast hr1
    have hc4 : (q : ℚ) ≤ 2 * (r : ℚ) + 1 := by exact_mod_cast hr2
    have hceil : ⌈(7 * (m : ℚ) + 2) / 2⌉ = ((q : ℕ) : ℤ) := by
      apply Int.ceil_eq_iff.mpr
      push_cast
      constructor <;> linarith [hc1, hc2]
    have hfloor : ⌊(((q : ℕ) : ℤ) : ℚ) / 2⌋ = ((r : ℕ) : ℤ) := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith [hc3, hc4]
    rw [hceil]
    exact hfloor
  have hrhs_eq : A047293 (n + 1) =
      ⌊(⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ := by
    simp only [A047293, A047293.P14738419033984554259.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hrhs_eq, hright n, hleft n]
  exact_mod_cast (show 2 * n - n / 4 = (7 * n + 3) / 2 / 2 by omega)
