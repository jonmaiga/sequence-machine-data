import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑[ogf((1+3x+3x^2)/(1+x))]]` -/
theorem A047346.P818813364505221675.correct : A047346.P818813364505221675.Spec := by
  intro n
  have hf0 : SequenceMachineLib.ogf [1, 3, 3] [1, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hf1val : SequenceMachineLib.ogf [1, 3, 3] [1, 1] 1 = 2 := by
    have h1 := SequenceMachineLib.ogf_apply [1, 3, 3] [1, 1] 1
    have hn1 : ([1, 3, 3] : List ℤ).getD 1 0 = 3 := rfl
    have hd1 : ([1, 1] : List ℤ).getD (1 - 0) 0 = 1 := rfl
    simp only [Finset.sum_range_one, hf0, hn1, hd1] at h1
    rw [h1]
    norm_num
  have hf2val : SequenceMachineLib.ogf [1, 3, 3] [1, 1] 2 = 1 := by
    have h2 := SequenceMachineLib.ogf_apply [1, 3, 3] [1, 1] 2
    have hn2 : ([1, 3, 3] : List ℤ).getD 2 0 = 3 := rfl
    have hd20 : ([1, 1] : List ℤ).getD (2 - 0) 0 = 0 := rfl
    have hd21 : ([1, 1] : List ℤ).getD (2 - 1) 0 = 1 := rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1val, hn2, hd20, hd21, zero_add] at h2
    rw [h2]
    norm_num
  have hf_alt : ∀ k, SequenceMachineLib.ogf [1, 3, 3] [1, 1] (k + 2) = (-1 : ℤ) ^ k := by
    intro k
    induction k with
    | zero =>
      simpa using hf2val
    | succ k ihk =>
      show SequenceMachineLib.ogf [1, 3, 3] [1, 1] (k + 3) = (-1 : ℤ) ^ (k + 1)
      have hlag := SequenceMachineLib.ogf_eq_lags [1, 3, 3] [1, 1] (k + 3) (by show 3 ≤ k + 3; omega) (by show 2 ≤ k + 3 + 1; omega)
      have hlen : ([1, 1] : List ℤ).length - 1 = 1 := rfl
      have hd1 : ([1, 1] : List ℤ).getD (0 + 1) 0 = 1 := rfl
      have hsum : (∑ j ∈ Finset.range (([1, 1] : List ℤ).length - 1), ([1, 1] : List ℤ).getD (j + 1) 0 * SequenceMachineLib.ogf [1, 3, 3] [1, 1] ((k + 3) - (j + 1))) = 1 * SequenceMachineLib.ogf [1, 3, 3] [1, 1] ((k + 3) - (0 + 1)) := by
        simp only [hlen, Finset.sum_range_succ, Finset.sum_range_zero, hd1, zero_add]
      rw [hlag, hsum]
      have e : k + 3 - (0 + 1) = k + 2 := by omega
      rw [e, ihk, pow_succ]
      ring
  have hf1_succ2 : ∀ m, P818813364505221675.f1 (m + 2) = P818813364505221675.f1 m + SequenceMachineLib.ogf [1, 3, 3] [1, 1] (m + 1) + SequenceMachineLib.ogf [1, 3, 3] [1, 1] (m + 2) := by
    intro m
    show (∑ j ∈ Finset.range (m + 2 + 1), SequenceMachineLib.ogf [1, 3, 3] [1, 1] j) = (∑ j ∈ Finset.range (m + 1), SequenceMachineLib.ogf [1, 3, 3] [1, 1] j) + SequenceMachineLib.ogf [1, 3, 3] [1, 1] (m + 1) + SequenceMachineLib.ogf [1, 3, 3] [1, 1] (m + 2)
    simp only [Finset.sum_range_succ]
  have ha_succ : ∀ m, P818813364505221675.a (m + 1) = P818813364505221675.a m + P818813364505221675.f1 (m + 1) := by
    intro m
    show (∑ j ∈ Finset.range (m + 1 + 1), P818813364505221675.f1 j) = (∑ j ∈ Finset.range (m + 1), P818813364505221675.f1 j) + P818813364505221675.f1 (m + 1)
    simp only [Finset.sum_range_succ]
  have hf1_0 : P818813364505221675.f1 0 = 1 := by
    show (∑ j ∈ Finset.range (0 + 1), SequenceMachineLib.ogf [1, 3, 3] [1, 1] j) = 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0]
  have hf1_1 : P818813364505221675.f1 1 = 3 := by
    show (∑ j ∈ Finset.range (1 + 1), SequenceMachineLib.ogf [1, 3, 3] [1, 1] j) = 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0, hf1val]
    norm_num
  have hf1_2 : P818813364505221675.f1 2 = 4 := by
    show (∑ j ∈ Finset.range (2 + 1), SequenceMachineLib.ogf [1, 3, 3] [1, 1] j) = 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0, hf1val, hf2val]
    norm_num
  have ha0 : P818813364505221675.a 0 = 1 := by
    show (∑ j ∈ Finset.range (0 + 1), P818813364505221675.f1 j) = 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf1_0]
  have ha1 : P818813364505221675.a 1 = 4 := by
    show (∑ j ∈ Finset.range (1 + 1), P818813364505221675.f1 j) = 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf1_0, hf1_1]
    norm_num
  have hpow_even : ∀ s : ℕ, (-1 : ℤ) ^ (2 * s) = 1 := by
    intro s
    rw [pow_mul]
    simp
  have hpow_odd : ∀ s : ℕ, (-1 : ℤ) ^ (2 * s + 1) = -1 := by
    intro s
    rw [pow_succ, pow_mul]
    simp
  have hF : ∀ t, P818813364505221675.f1 (2 * t + 1) = 3 ∧ P818813364505221675.f1 (2 * t + 2) = 4 := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simpa using hf1_1, by simpa using hf1_2⟩
    | succ t iht =>
      obtain ⟨ih1, ih2⟩ := iht
      constructor
      · have g1 : SequenceMachineLib.ogf [1, 3, 3] [1, 1] ((2 * t + 1) + 1) = 1 := by
          rw [show (2 * t + 1) + 1 = 2 * t + 2 by ring, hf_alt (2 * t), hpow_even t]
        have g2 : SequenceMachineLib.ogf [1, 3, 3] [1, 1] ((2 * t + 1) + 2) = -1 := by
          rw [hf_alt (2 * t + 1), hpow_odd t]
        rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, hf1_succ2 (2 * t + 1), ih1, g1, g2]
        norm_num
      · have g1 : SequenceMachineLib.ogf [1, 3, 3] [1, 1] ((2 * t + 2) + 1) = -1 := by
          rw [show (2 * t + 2) + 1 = (2 * t + 1) + 2 by ring, hf_alt (2 * t + 1), hpow_odd t]
        have g2 : SequenceMachineLib.ogf [1, 3, 3] [1, 1] ((2 * t + 2) + 2) = 1 := by
          rw [hf_alt (2 * t + 2), show 2 * t + 2 = 2 * (t + 1) by ring, hpow_even (t + 1)]
        rw [show 2 * (t + 1) + 2 = (2 * t + 2) + 2 by ring, hf1_succ2 (2 * t + 2), ih2, g1, g2]
        norm_num
  have hA : ∀ t, P818813364505221675.a (2 * t) = 7 * (t : ℤ) + 1 ∧ P818813364505221675.a (2 * t + 1) = 7 * (t : ℤ) + 4 := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simpa using ha0, by simpa using ha1⟩
    | succ t iht =>
      obtain ⟨ih1, ih2⟩ := iht
      have hfirst : P818813364505221675.a (2 * (t + 1)) = 7 * ((t + 1 : ℕ) : ℤ) + 1 := by
        rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, ha_succ (2 * t + 1), show (2 * t + 1) + 1 = 2 * t + 2 by ring, (hF t).2, ih2]
        push_cast
        ring
      have hsecond : P818813364505221675.a (2 * (t + 1) + 1) = 7 * ((t + 1 : ℕ) : ℤ) + 4 := by
        rw [show 2 * (t + 1) + 1 = (2 * t + 2) + 1 by ring, ha_succ (2 * t + 2), show 2 * t + 2 = 2 * (t + 1) by ring, hfirst, (hF (t + 1)).1]
        push_cast
        ring
      exact ⟨hfirst, hsecond⟩
  have hRhsEven : ∀ t, A047346 (2 * t + 1) = 7 * (t : ℤ) + 1 := by
    intro t
    simp only [A047346, A047346.P15338646507102872476.a, SequenceMachineLib.memo_apply]
    rw [show 2 * t + 1 - 1 = 2 * t by omega, Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hRhsOdd : ∀ t, A047346 (2 * t + 1 + 1) = 7 * (t : ℤ) + 4 := by
    intro t
    simp only [A047346, A047346.P15338646507102872476.a, SequenceMachineLib.memo_apply]
    rw [show 2 * t + 1 + 1 - 1 = 2 * t + 1 by omega, Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t ∨ n = 2 * t + 1 := ⟨n / 2, by omega⟩
  · rw [(hA t).1, hRhsEven t]
  · rw [(hA t).2, hRhsOdd t]
