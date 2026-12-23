import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n²%7*n-1]` -/
theorem A047302.P8786450216819907448.correct : A047302.P8786450216819907448.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P8786450216819907448.f1 j =
      ((j ^ 2 % 7 * j : ℕ) : ℤ) - 1 := by
    intro j
    simp only [P8786450216819907448.f1, SequenceMachineLib.memo_apply]
  have hit : ∀ x : ℕ, x % 7 = 0 ∨ x % 7 = 5 →
      ∃ j, P8786450216819907448.f1 j = (x : ℤ) := by
    intro x hx
    refine ⟨x + 1, ?_⟩
    rw [hf1]
    have hsq : (x + 1) ^ 2 % 7 = 1 := by
      rcases hx with hx | hx
      · obtain ⟨k, hk⟩ : ∃ k, x = 7 * k := ⟨x / 7, by omega⟩
        rw [hk]
        have hexp : (7 * k + 1) ^ 2 = 1 + 7 * (7 * k ^ 2 + 2 * k) := by ring
        rw [hexp]
        omega
      · obtain ⟨k, hk⟩ : ∃ k, x = 7 * k + 5 := ⟨x / 7, by omega⟩
        rw [hk]
        have hexp : (7 * k + 5 + 1) ^ 2 =
            1 + 7 * (7 * k ^ 2 + 12 * k + 5) := by ring
        rw [hexp]
        omega
    rw [hsq]
    push_cast <;> ring
  have hp_iff : ∀ x : ℕ,
      (∀ j, P8786450216819907448.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 0 ∧ x % 7 ≠ 5 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := hit x (Or.inl hx)
        exact h j hj
      · intro hx
        obtain ⟨j, hj⟩ := hit x (Or.inr hx)
        exact h j hj
    · intro hx j hj
      obtain ⟨hx0, hx5⟩ := hx
      rw [hf1 j] at hj
      have h2 : ((j ^ 2 % 7 * j : ℕ) : ℤ) = (x : ℤ) + 1 := by linarith
      have hjN : j ^ 2 % 7 * j = x + 1 := by exact_mod_cast h2
      have hcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
          j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
        have hlt := Nat.mod_lt j (show 0 < 7 by norm_num)
        omega
      rcases hcases with hr | hr | hr | hr | hr | hr | hr
      · have hc : j ^ 2 % 7 = 0 := by
          rw [Nat.pow_mod, hr]
        rw [hc] at hjN
        omega
      · have hc : j ^ 2 % 7 = 1 := by
          rw [Nat.pow_mod, hr]
        rw [hc] at hjN
        apply hx0
        omega
      · have hc : j ^ 2 % 7 = 4 := by
          rw [Nat.pow_mod, hr]
        rw [hc] at hjN
        apply hx0
        omega
      · have hc : j ^ 2 % 7 = 2 := by
          rw [Nat.pow_mod, hr]
        rw [hc] at hjN
        apply hx5
        omega
      · have hc : j ^ 2 % 7 = 2 := by
          rw [Nat.pow_mod, hr]
        rw [hc] at hjN
        apply hx0
        omega
      · have hc : j ^ 2 % 7 = 4 := by
          rw [Nat.pow_mod, hr]
        rw [hc] at hjN
        apply hx5
        omega
      · have hc : j ^ 2 % 7 = 1 := by
          rw [Nat.pow_mod, hr]
        rw [hc] at hjN
        apply hx5
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P8786450216819907448.f1 j ≠ (x : ℤ)) m =
        5 * (m / 7) + m % 7 - (m % 7 + 6) / 7 - (m % 7) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      have hm7 : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
          m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by
        have hlt := Nat.mod_lt m (show 0 < 7 by norm_num)
        omega
      rcases hm7 with hr | hr | hr | hr | hr | hr | hr
      · have hpm : ¬ (∀ j, P8786450216819907448.f1 j ≠ (m : ℤ)) :=
          fun hp => ((hp_iff m).mp hp).1 hr
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P8786450216819907448.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hpm]
        omega
      · have hpm : ∀ j, P8786450216819907448.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hpm]
        omega
      · have hpm : ∀ j, P8786450216819907448.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hpm]
        omega
      · have hpm : ∀ j, P8786450216819907448.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hpm]
        omega
      · have hpm : ¬ (∀ j, P8786450216819907448.f1 j ≠ (m : ℤ)) :=
          fun hp => ((hp_iff m).mp hp).2 hr
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P8786450216819907448.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hpm]
        omega
  have hrcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    have hlt := Nat.mod_lt n (show 0 < 5 by norm_num)
    omega
  have hv_div : (7 * (n / 5) + (n % 5) + 1 + (n % 5) / 4) / 7 = n / 5 := by
    rcases hrcases with hr | hr | hr | hr | hr <;> omega
  have hv_mod : (7 * (n / 5) + (n % 5) + 1 + (n % 5) / 4) % 7 =
      (n % 5) + 1 + (n % 5) / 4 := by
    rcases hrcases with hr | hr | hr | hr | hr <;> omega
  have hpC : ∀ j, P8786450216819907448.f1 j ≠
      ((7 * (n / 5) + (n % 5) + 1 + (n % 5) / 4 : ℕ) : ℤ) := by
    refine (hp_iff _).mpr ⟨?_, ?_⟩ <;> rw [hv_mod] <;>
      rcases hrcases with hr | hr | hr | hr | hr <;> omega
  have hcountC : Nat.count (fun x => ∀ j, P8786450216819907448.f1 j ≠ (x : ℤ))
      (7 * (n / 5) + (n % 5) + 1 + (n % 5) / 4) = n := by
    rw [hcount, hv_div, hv_mod]
    rcases hrcases with hr | hr | hr | hr | hr <;> omega
  have hnth : Nat.nth (fun x => ∀ j, P8786450216819907448.f1 j ≠ (x : ℤ)) n =
      7 * (n / 5) + (n % 5) + 1 + (n % 5) / 4 := by
    have h := Nat.nth_count
      (p := fun x => ∀ j, P8786450216819907448.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : P8786450216819907448.a n =
      Nat.nth (fun x => ∀ j, P8786450216819907448.f1 j ≠ (x : ℤ)) n := by
    simp only [P8786450216819907448.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have gn0 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 0 0 = 1 := by decide
  have gn1 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 1 0 = 1 := by decide
  have gn2 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 2 0 = 1 := by decide
  have gn3 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 3 0 = 1 := by decide
  have gn4 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 4 0 = 2 := by decide
  have gn5 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 5 0 = 1 := by decide
  have gd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have gd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have gd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
  have gd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := by decide
  have gd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := by decide
  have gd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := by decide
  have hb0 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero, gn0]
  have hb1 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, gn1, gd1]
  have hb2 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, gn2, gd1, gd2]
  have hb3 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, gn3, gd1, gd2, gd3]
  have hb4 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, gn4, gd1, gd2, gd3, gd4]
  have hb5 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 5 = 8 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4, gn5, gd1, gd2, gd3, gd4, gd5]
  have key : ∀ k : ℕ, SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] k =
      ((7 * (k / 5) + (k % 5) + 1 + (k % 5) / 4 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    by_cases hk : k < 6
    · interval_cases k
      · rw [hb0]
        norm_num
      · rw [hb1]
        norm_num
      · rw [hb2]
        norm_num
      · rw [hb3]
        norm_num
      · rw [hb4]
        norm_num
      · rw [hb5]
        norm_num
    · have hk6 : 6 ≤ k := by omega
      have hrec : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1]
          [1, -1, 0, 0, 0, -1, 1] k =
          SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k - 1) +
          SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k - 5) -
          SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k - 6) := by
        rw [SequenceMachineLib.ogf_eq_lags [1, 1, 1, 1, 2, 1]
          [1, -1, 0, 0, 0, -1, 1] k (by simp; omega) (by simp; omega)]
        simp [Finset.sum_range_succ, gd1, gd2, gd3, gd4, gd5, gd6] <;> ring
      rw [hrec, IH (k - 1) (by omega), IH (k - 5) (by omega),
        IH (k - 6) (by omega)]
      push_cast
      have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by
        have hlt := Nat.mod_lt k (show 0 < 5 by norm_num)
        omega
      rcases hr with hr | hr | hr | hr | hr <;> omega
  rw [ha_eq, hnth]
  have hRHS : A047302 (n + 1) = SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] n := by
    simp [A047302, A047302.P12476542973897248559.a]
  rw [hRHS]
  exact (key n).symm
