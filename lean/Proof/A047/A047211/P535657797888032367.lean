import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(2, char[2*(n+1)])]` -/
theorem A047211.P535657797888032367.correct : A047211.P535657797888032367.Spec := by
  intro n
  have hf2 : ∀ k, A047211.P535657797888032367.f2 k = 2 * (k + 1) := by
    intro k
    simp only [A047211.P535657797888032367.f2, SequenceMachineLib.memo_apply]
  have hf1 : ∀ k, A047211.P535657797888032367.f1 k =
      if (k % 2 = 0 ∧ k ≠ 0) then 3 else 2 := by
    intro k
    by_cases hk : k % 2 = 0 ∧ k ≠ 0
    · have hex : ∃ j, A047211.P535657797888032367.f2 j = k := by
        use k / 2 - 1
        rw [hf2 (k / 2 - 1)]
        omega
      simp only [A047211.P535657797888032367.f1, SequenceMachineLib.memo_apply]
      simp [hk, hex]
    · have hnex : ¬ ∃ j, A047211.P535657797888032367.f2 j = k := by
        rintro ⟨j, hj⟩
        rw [hf2 j] at hj
        apply hk
        constructor <;> omega
      simp only [A047211.P535657797888032367.f1, SequenceMachineLib.memo_apply]
      simp [hk, hnex]
  have ha_form : ∀ k, A047211.P535657797888032367.a k = 2 * (k + 1) + k / 2 := by
    intro k
    induction k with
    | zero =>
      have hz : A047211.P535657797888032367.a 0 =
          A047211.P535657797888032367.f1 0 := by
        simp only [A047211.P535657797888032367.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hz, hf1 0]
      simp
    | succ k IH =>
      show A047211.P535657797888032367.a (k + 1) =
        2 * ((k + 1) + 1) + (k + 1) / 2
      have hs : A047211.P535657797888032367.a (k + 1) =
          A047211.P535657797888032367.a k +
            A047211.P535657797888032367.f1 (k + 1) := by
        simp only [A047211.P535657797888032367.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ]
      rw [hs, IH, hf1 (k + 1)]
      by_cases hk : (k + 1) % 2 = 0 ∧ k + 1 ≠ 0
      · rw [if_pos hk]
        have hk2 : (k + 1) % 2 = 0 := hk.1
        omega
      · rw [if_neg hk]
        have hmod : ¬ (k + 1) % 2 = 0 := by
          intro hm
          exact hk ⟨hm, by omega⟩
        have hlt : (k + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
  rw [ha_form n]
  have hA : A047211 (n + 1) =
      ⌊((5 * (n + 1) : ℤ) - 1 : ℚ) / 2⌋ := by
    simp only [A047211, A047211.P10684365419196022645.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hA]
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨m, rfl⟩ := hn
    have hdiv : (m + m) / 2 = m := by omega
    symm
    rw [Int.floor_eq_iff, hdiv]
    constructor <;> push_cast <;> linarith
  · obtain ⟨m, rfl⟩ := hn
    have hdiv : (2 * m + 1) / 2 = m := by omega
    symm
    rw [Int.floor_eq_iff, hdiv]
    constructor <;> push_cast <;> linarith
