import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑[ogf((2+3x+2x^2)/(1+x))]]` -/
theorem A047385.P3344398778500708045.correct : A047385.P3344398778500708045.Spec := by
  have hf2_eq : ∀ m : ℕ, P3344398778500708045.f2 m =
      SequenceMachineLib.ogf [2, 3, 2] [1, 1] m := by
    intro m
    simp [P3344398778500708045.f2]
  have hnum0 : ([2, 3, 2] : List ℤ).getD 0 0 = 2 := rfl
  have hnum1 : ([2, 3, 2] : List ℤ).getD 1 0 = 3 := rfl
  have hnum2 : ([2, 3, 2] : List ℤ).getD 2 0 = 2 := rfl
  have hden1 : ([1, 1] : List ℤ).getD 1 0 = 1 := rfl
  have hden2 : ([1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have hogf0 : SequenceMachineLib.ogf [2, 3, 2] [1, 1] 0 = 2 := by
    rw [SequenceMachineLib.ogf_zero]
    exact hnum0
  have hogf1 : SequenceMachineLib.ogf [2, 3, 2] [1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnum1, hden1, hogf0]
  have hogf2 : SequenceMachineLib.ogf [2, 3, 2] [1, 1] 2 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnum2, hden1, hden2, hogf0, hogf1]
  have hf2_0 : P3344398778500708045.f2 0 = 2 := by
    rw [hf2_eq 0]
    exact hogf0
  have hf2_1 : P3344398778500708045.f2 1 = 1 := by
    rw [hf2_eq 1]
    exact hogf1
  have hf2_2 : P3344398778500708045.f2 2 = 1 := by
    rw [hf2_eq 2]
    exact hogf2
  have hlag : ∀ m : ℕ, 3 ≤ m →
      P3344398778500708045.f2 m = -P3344398778500708045.f2 (m - 1) := by
    intro m hm
    rw [hf2_eq m, hf2_eq (m - 1)]
    have h := SequenceMachineLib.ogf_eq_lags ([2, 3, 2] : List ℤ)
      ([1, 1] : List ℤ) m (by simp; omega) (by simp; omega)
    rw [h]
    norm_num [Finset.sum_range_succ, hden1] <;> ring
  have hf2_3 : P3344398778500708045.f2 3 = -1 := by
    have h := hlag 3 (by omega)
    rw [show 3 - 1 = 2 by omega] at h
    rw [h, hf2_2]
  have hf2_4 : P3344398778500708045.f2 4 = 1 := by
    have h := hlag 4 (by omega)
    rw [show 4 - 1 = 3 by omega] at h
    simp [h, hf2_3]
  have hf1_eq : ∀ m : ℕ, P3344398778500708045.f1 m =
      ∑ j ∈ Finset.range (m + 1), P3344398778500708045.f2 j := by
    intro m
    simp [P3344398778500708045.f1]
  have ha_eq : ∀ m : ℕ, P3344398778500708045.a m =
      ∑ j ∈ Finset.range (m + 1), P3344398778500708045.f1 j := by
    intro m
    simp [P3344398778500708045.a]
  have hf1_succ : ∀ m : ℕ, P3344398778500708045.f1 (m + 1) =
      P3344398778500708045.f1 m + P3344398778500708045.f2 (m + 1) := by
    intro m
    rw [hf1_eq (m + 1), hf1_eq m, Finset.sum_range_succ]
  have ha_succ : ∀ m : ℕ, P3344398778500708045.a (m + 1) =
      P3344398778500708045.a m + P3344398778500708045.f1 (m + 1) := by
    intro m
    rw [ha_eq (m + 1), ha_eq m, Finset.sum_range_succ]
  have hf1_0 : P3344398778500708045.f1 0 = 2 := by
    rw [hf1_eq 0]
    norm_num [Finset.sum_range_succ, hf2_0]
  have hf1_1 : P3344398778500708045.f1 1 = 3 := by
    simpa [hf1_0, hf2_1] using hf1_succ 0
  have hf1_2 : P3344398778500708045.f1 2 = 4 := by
    simpa [hf1_1, hf2_2] using hf1_succ 1
  have ha_0 : P3344398778500708045.a 0 = 2 := by
    rw [ha_eq 0]
    norm_num [Finset.sum_range_succ, hf1_0]
  have ha_1 : P3344398778500708045.a 1 = 5 := by
    simpa [ha_0, hf1_1] using ha_succ 0
  have ha_2 : P3344398778500708045.a 2 = 9 := by
    simpa [ha_1, hf1_2] using ha_succ 1
  have hmain : ∀ k : ℕ,
      P3344398778500708045.f2 (2 * k + 3) = -1 ∧
      P3344398778500708045.f2 (2 * k + 4) = 1 ∧
      P3344398778500708045.f1 (2 * k + 1) = 3 ∧
      P3344398778500708045.f1 (2 * k + 2) = 4 ∧
      P3344398778500708045.a (2 * k + 1) = 7 * (k : ℤ) + 5 ∧
      P3344398778500708045.a (2 * k + 2) = 7 * (k : ℤ) + 9 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hf2_3
      · simpa using hf2_4
      · simpa using hf1_1
      · simpa using hf1_2
      · simpa using ha_1
      · simpa using ha_2
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih
      have hf2_odd : P3344398778500708045.f2 (2 * k + 5) = -1 := by
        have h := hlag (2 * k + 5) (by omega)
        rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega] at h
        rw [h, ih2]
      have hf2_even : P3344398778500708045.f2 (2 * k + 6) = 1 := by
        have h := hlag (2 * k + 6) (by omega)
        rw [show 2 * k + 6 - 1 = 2 * k + 5 by omega] at h
        rw [h, hf2_odd] <;> norm_num
      have hf1_odd : P3344398778500708045.f1 (2 * k + 3) = 3 := by
        have h := hf1_succ (2 * k + 2)
        rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega] at h
        rw [h, ih4, ih1] <;> norm_num
      have hf1_even : P3344398778500708045.f1 (2 * k + 4) = 4 := by
        have h := hf1_succ (2 * k + 3)
        rw [show 2 * k + 3 + 1 = 2 * k + 4 by omega] at h
        rw [h, hf1_odd, ih2] <;> norm_num
      have ha_odd : P3344398778500708045.a (2 * k + 3) = 7 * (k : ℤ) + 12 := by
        have h := ha_succ (2 * k + 2)
        rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega] at h
        rw [h, ih6, hf1_odd] <;> ring
      have ha_even : P3344398778500708045.a (2 * k + 4) = 7 * (k : ℤ) + 16 := by
        have h := ha_succ (2 * k + 3)
        rw [show 2 * k + 3 + 1 = 2 * k + 4 by omega] at h
        rw [h, ha_odd, hf1_even] <;> ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show 2 * (k + 1) + 3 = 2 * k + 5 by omega]
        exact hf2_odd
      · rw [show 2 * (k + 1) + 4 = 2 * k + 6 by omega]
        exact hf2_even
      · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
        exact hf1_odd
      · rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega]
        exact hf1_even
      · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, ha_odd]
        push_cast
        ring
      · rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega, ha_even]
        push_cast
        ring
  have hfloor1 : ∀ k : ℕ,
      ⌊((((2 * k + 1 : ℕ) : ℚ) + 1) / 2)⌋ = (k : ℤ) + 1 := by
    intro k
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hfloor2 : ∀ k : ℕ,
      ⌊((((2 * k + 2 : ℕ) : ℚ) + 1) / 2)⌋ = (k : ℤ) + 1 := by
    intro k
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hRHS : ∀ n : ℕ, A047385 (n + 1) =
      4 * ((n : ℤ) + 1) - 2 - ⌊(((n : ℚ) + 1) / 2)⌋ := by
    intro n
    simp only [A047385, P5979542889575210673.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  intro n
  rw [hRHS n]
  by_cases hn : n = 0
  · subst hn
    rw [ha_0]
    norm_num
  · have hex : ∃ k : ℕ, n = 2 * k + 1 ∨ n = 2 * k + 2 := by
      refine ⟨(n - 1) / 2, ?_⟩
      omega
    obtain ⟨k, rfl | rfl⟩ := hex
    · rw [(hmain k).2.2.2.2.1, hfloor1 k]
      push_cast
      ring
    · rw [(hmain k).2.2.2.2.2, hfloor2 k]
      push_cast
      ring
