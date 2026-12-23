import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[A164117(n)²]+2` -/
theorem A047307.P16053337603497641587.correct : A047307.P16053337603497641587.Spec := by
  intro n
  have hcdef : ∀ m, P8705197779479072649.a m = SequenceMachineLib.rec [3, 4, 5, 6, 10] (fun k a => a (k - 1) + a (k - 4) - a (k - 5)) m := by
    intro m
    simp [P8705197779479072649.a]
  have hc0 : P8705197779479072649.a 0 = 3 := by simp [hcdef, SequenceMachineLib.rec_of_lt]
  have hc1 : P8705197779479072649.a 1 = 4 := by simp [hcdef, SequenceMachineLib.rec_of_lt]
  have hc2 : P8705197779479072649.a 2 = 5 := by simp [hcdef, SequenceMachineLib.rec_of_lt]
  have hc3 : P8705197779479072649.a 3 = 6 := by simp [hcdef, SequenceMachineLib.rec_of_lt]
  have hc4 : P8705197779479072649.a 4 = 10 := by simp [hcdef, SequenceMachineLib.rec_of_lt]
  have hcrec : ∀ m, 5 ≤ m → P8705197779479072649.a m = P8705197779479072649.a (m - 1) + P8705197779479072649.a (m - 4) - P8705197779479072649.a (m - 5) := by
    intro m hm
    have h1 : m - 1 < m := by omega
    have h2 : m - 4 < m := by omega
    have h3 : m - 5 < m := by omega
    rw [hcdef m, SequenceMachineLib.rec_of_le [3, 4, 5, 6, 10] (fun k a => a (k - 1) + a (k - 4) - a (k - 5)) (by show 5 ≤ m; omega)]
    simp [h1, h2, h3, hcdef]
  have hb0 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hb1 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 1 = -1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0]
    decide
  have hb2 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 2 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0, hb1]
    decide
  have hb3 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 3 = -1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0, hb1, hb2]
    decide
  have hb4 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 4 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0, hb1, hb2, hb3]
    decide
  have hb5 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 5 = -1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0, hb1, hb2, hb3, hb4]
    decide
  have hb6 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 6 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0, hb1, hb2, hb3, hb4, hb5]
    decide
  have hb7 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 7 = -1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]
    decide
  have hb8 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 8 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    decide
  have hb9 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 9 = -1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]
    decide
  have hb10 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 10 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
    decide
  have hb11 : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] 11 = -1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10]
    decide
  have hd1 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 1 0 = 0 := by decide
  have hd2 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 2 0 = -1 := by decide
  have hd3 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 3 0 = 0 := by decide
  have hd4 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 4 0 = -1 := by decide
  have hd5 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 5 0 = -1 := by decide
  have hd6 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 6 0 = 1 := by decide
  have hd7 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 7 0 = 1 := by decide
  have hd8 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 8 0 = 0 := by decide
  have hd9 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 9 0 = 1 := by decide
  have hd10 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 10 0 = 0 := by decide
  have hd11 : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).getD 11 0 = -1 := by decide
  have hper : ∀ k, 1 ≤ k → SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] (k + 4) = SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      intro hk
      by_cases hk8 : 8 ≤ k
      · have hlag := SequenceMachineLib.ogf_eq_lags [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] (k + 4) (by show 12 ≤ k + 4; omega) (by show 12 ≤ k + 4 + 1; omega)
        have hdenlen : ([1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] : List ℤ).length = 12 := rfl
        simp [hdenlen, Finset.sum_range_succ, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11] at hlag
        try rw [show k + 4 - 2 = k + 2 by omega] at hlag
        try rw [show k + 4 - 4 = k by omega] at hlag
        try rw [show k + 4 - 5 = k - 1 by omega] at hlag
        try rw [show k + 4 - 6 = k - 2 by omega] at hlag
        try rw [show k + 4 - 7 = k - 3 by omega] at hlag
        try rw [show k + 4 - 9 = k - 5 by omega] at hlag
        try rw [show k + 4 - 11 = k - 7 by omega] at hlag
        have hpA : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] (k + 2) = SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] (k - 2) := by
          have hh := IH (k - 2) (by omega) (by omega)
          rwa [show k - 2 + 4 = k + 2 by omega] at hh
        have hpB : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] (k - 7) = SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] (k - 3) := by
          have hh := IH (k - 7) (by omega) (by omega)
          rw [show k - 7 + 4 = k - 3 by omega] at hh
          exact hh.symm
        have hpC : SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] (k - 5) = SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] (k - 1) := by
          have hh := IH (k - 5) (by omega) (by omega)
          rw [show k - 5 + 4 = k - 1 by omega] at hh
          exact hh.symm
        rw [hlag]
        linear_combination hpA - hpC + hpB
      · have hklt : k < 8 := by omega
        interval_cases k <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11]
  have hmain : ∀ m, (∑ j ∈ Finset.range (m + 1), (SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] j) ^ 2) + 2 = P8705197779479072649.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm5 : 5 ≤ m
      · have ih1 := IH (m - 1) (by omega)
        rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at ih1
        have ih4 := IH (m - 4) (by omega)
        have ih5 := IH (m - 5) (by omega)
        have hsum4 : (∑ j ∈ Finset.range ((m - 4) + 1), (SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] j) ^ 2) = (∑ j ∈ Finset.range ((m - 5) + 1), (SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] j) ^ 2) + (SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] (m - 4)) ^ 2 := by
          rw [show (m - 4) + 1 = ((m - 5) + 1) + 1 by omega, Finset.sum_range_succ, show (m - 5) + 1 = m - 4 by omega]
        have hsq : (SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] m) ^ 2 = (SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] (m - 4)) ^ 2 := by
          have hpp := hper (m - 4) (by omega)
          rw [show m - 4 + 4 = m by omega] at hpp
          rw [hpp]
        rw [Finset.sum_range_succ, hcrec m hm5]
        linear_combination ih1 + ih4 - ih5 - hsum4 + hsq
      · have hmlt : m < 5 := by omega
        interval_cases m <;> norm_num [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hc0, hc1, hc2, hc3, hc4]
  have hA : ∀ m, A164117 m = SequenceMachineLib.ogf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] [1, 0, -1, 0, -1, -1, 1, 1, 0, 1, 0, -1] m := by
    intro m
    simp [A164117, A164117.P13940159785774736757.a]
  simp only [P16053337603497641587.a, P16053337603497641587.f1, SequenceMachineLib.memo_apply, A047307, show n + 1 - 1 = n by omega, hA]
  exact hmain n
