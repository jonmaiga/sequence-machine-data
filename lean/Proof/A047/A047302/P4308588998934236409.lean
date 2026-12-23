import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, ∑[n]%5)]-1` -/
theorem A047302.P4308588998934236409.correct : A047302.P4308588998934236409.Spec := by
  have hf2 : ∀ j : ℕ, P4308588998934236409.f2 j = j := by
    intro j
    simp [P4308588998934236409.f2]
  have hper : ∀ n : ℕ, P4308588998934236409.f1 (n + 5) = P4308588998934236409.f1 n := by
    intro n
    have hsum : (∑ j ∈ Finset.range (n + 5 + 1), P4308588998934236409.f2 j) =
        (∑ j ∈ Finset.range (n + 1), P4308588998934236409.f2 j) + 5 * (n + 3) := by
      simp only [Finset.sum_range_succ, hf2, Finset.sum_range_zero]
      ring
    simp only [P4308588998934236409.f1, SequenceMachineLib.memo_apply]
    rw [hsum]
    have hmod : ((∑ j ∈ Finset.range (n + 1), P4308588998934236409.f2 j) + 5 * (n + 3)) % 5 =
        (∑ j ∈ Finset.range (n + 1), P4308588998934236409.f2 j) % 5 := by omega
    rw [hmod]
  have hf0 : P4308588998934236409.f1 0 = 2 := by
    simp [P4308588998934236409.f1, hf2, Finset.sum_range_succ]
  have hf1 : P4308588998934236409.f1 1 = 1 := by
    simp [P4308588998934236409.f1, hf2, Finset.sum_range_succ]
  have hf2v : P4308588998934236409.f1 2 = 1 := by
    simp [P4308588998934236409.f1, hf2, Finset.sum_range_succ]
  have hf3 : P4308588998934236409.f1 3 = 1 := by
    simp [P4308588998934236409.f1, hf2, Finset.sum_range_succ]
  have hf4 : P4308588998934236409.f1 4 = 2 := by
    simp [P4308588998934236409.f1, hf2, Finset.sum_range_succ]
  have hf5 : P4308588998934236409.f1 5 = 2 := by
    have h := hper 0
    simpa [hf0] using h
  have hdiff : ∀ n : ℕ, P4308588998934236409.a (n + 1) - P4308588998934236409.a n =
      ((P4308588998934236409.f1 (n + 1) : ℕ) : ℤ) := by
    intro n
    simp only [P4308588998934236409.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hLrec : ∀ k : ℕ, P4308588998934236409.a (k + 6) =
      P4308588998934236409.a (k + 5) + P4308588998934236409.a (k + 1) -
        P4308588998934236409.a k := by
    intro k
    have d1 := hdiff (k + 5)
    have d2 := hdiff k
    have hp := hper (k + 1)
    have e1 : k + 5 + 1 = k + 6 := by omega
    have e2 : k + 1 + 5 = k + 6 := by omega
    rw [e1] at d1
    rw [e2] at hp
    have hpZ : ((P4308588998934236409.f1 (k + 6) : ℕ) : ℤ) =
        ((P4308588998934236409.f1 (k + 1) : ℕ) : ℤ) := by rw [hp]
    linarith [d1, d2, hpZ]
  have hgN0 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 0 0 = 1 := by decide
  have hgN1 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 1 0 = 1 := by decide
  have hgN2 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 2 0 = 1 := by decide
  have hgN3 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 3 0 = 1 := by decide
  have hgN4 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 4 0 = 2 := by decide
  have hgN5 : ([1, 1, 1, 1, 2, 1] : List ℤ).getD 5 0 = 1 := by decide
  have hgD1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have hgD2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have hgD3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
  have hgD4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := by decide
  have hgD5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := by decide
  have hgD6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := by decide
  have hb0 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 1 := by
    norm_num [SequenceMachineLib.ogf_zero, hgN0]
  have hb1 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hgN1, hgD1]
  have hb2 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hgN2, hgD1, hgD2]
  have hb3 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hgN3, hgD1, hgD2, hgD3]
  have hb4 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hgN4, hgD1, hgD2, hgD3, hgD4]
  have hb5 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 8 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hgN5, hgD1, hgD2, hgD3, hgD4, hgD5]
  have hRrec : ∀ k : ℕ, SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k + 6) =
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k + 5) +
        SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k + 1) -
        SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] k := by
    intro k
    have hlenD : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := by decide
    have hlenN : ([1, 1, 1, 1, 2, 1] : List ℤ).length = 6 := by decide
    have h := SequenceMachineLib.ogf_eq_lags [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k + 6) (by omega) (by omega)
    rw [hlenD] at h
    have e1 : k + 6 - 1 = k + 5 := by omega
    have e5 : k + 6 - 5 = k + 1 := by omega
    have e6 : k + 6 - 6 = k := by omega
    rw [h]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, e1, e5, e6, hgD1, hgD2, hgD3, hgD4, hgD5, hgD6]; ring
  have ha0 : P4308588998934236409.a 0 = 1 := by
    simp [P4308588998934236409.a, Finset.sum_range_succ, hf0]
  have ha1 : P4308588998934236409.a 1 = 2 := by
    simp [P4308588998934236409.a, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P4308588998934236409.a 2 = 3 := by
    simp [P4308588998934236409.a, Finset.sum_range_succ, hf0, hf1, hf2v]
  have ha3 : P4308588998934236409.a 3 = 4 := by
    simp [P4308588998934236409.a, Finset.sum_range_succ, hf0, hf1, hf2v, hf3]
  have ha4 : P4308588998934236409.a 4 = 6 := by
    simp [P4308588998934236409.a, Finset.sum_range_succ, hf0, hf1, hf2v, hf3, hf4]
  have ha5 : P4308588998934236409.a 5 = 8 := by
    simp [P4308588998934236409.a, Finset.sum_range_succ, hf0, hf1, hf2v, hf3, hf4, hf5]
  have hR : ∀ n : ℕ, A047302 (n + 1) =
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [A047302, A047302.P12476542973897248559.a]
  have key : ∀ n : ℕ, P4308588998934236409.a n =
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 6
    · interval_cases n
      · rw [ha0, hb0]
      · rw [ha1, hb1]
      · rw [ha2, hb2]
      · rw [ha3, hb3]
      · rw [ha4, hb4]
      · rw [ha5, hb5]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 6 := ⟨n - 6, by omega⟩
      rw [hLrec k, hRrec k, ih (k + 5) (by omega), ih (k + 1) (by omega), ih k (by omega)]
  intro n
  rw [key n, hR n]
