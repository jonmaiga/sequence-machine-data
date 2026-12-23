import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, ∑[n]%5)]-1` -/
theorem A047314.P7832033444727920372.correct : A047314.P7832033444727920372.Spec := by
  intro n
  have hf2 : ∀ j, P7832033444727920372.f2 j = j := by
    intro j
    simp [P7832033444727920372.f2]
  have hT2 : ∀ k, 2 * (∑ j ∈ Finset.range (k + 1), P7832033444727920372.f2 j) = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp [hf2]
    | succ k ih =>
      rw [Finset.sum_range_succ, hf2 (k + 1)]
      have hexp : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
  have hsum5 : ∀ k, (∑ j ∈ Finset.range (k + 5 + 1), P7832033444727920372.f2 j) =
      (∑ j ∈ Finset.range (k + 1), P7832033444727920372.f2 j) + (5 * k + 15) := by
    intro k
    have h1 := hT2 (k + 5)
    have h0 := hT2 k
    have hexp : (k + 5) * (k + 5 + 1) = k * (k + 1) + (10 * k + 30) := by ring
    omega
  have hf1per : ∀ k, P7832033444727920372.f1 (k + 5) = P7832033444727920372.f1 k := by
    intro k
    simp only [P7832033444727920372.f1, SequenceMachineLib.memo_apply]
    rw [hsum5 k]
    have hmod : ((∑ j ∈ Finset.range (k + 1), P7832033444727920372.f2 j) + (5 * k + 15)) % 5 =
        (∑ j ∈ Finset.range (k + 1), P7832033444727920372.f2 j) % 5 := by omega
    rw [hmod]
  have hf10 : P7832033444727920372.f1 0 = 1 := by
    norm_num [P7832033444727920372.f1, hf2, Finset.sum_range_succ]
  have hf11 : P7832033444727920372.f1 1 = 1 := by
    norm_num [P7832033444727920372.f1, hf2, Finset.sum_range_succ]
  have hf12 : P7832033444727920372.f1 2 = 3 := by
    norm_num [P7832033444727920372.f1, hf2, Finset.sum_range_succ]
  have hf13 : P7832033444727920372.f1 3 = 1 := by
    norm_num [P7832033444727920372.f1, hf2, Finset.sum_range_succ]
  have hf14 : P7832033444727920372.f1 4 = 1 := by
    norm_num [P7832033444727920372.f1, hf2, Finset.sum_range_succ]
  have hf15 : P7832033444727920372.f1 5 = 1 := by
    norm_num [P7832033444727920372.f1, hf2, Finset.sum_range_succ]
  have hdiff : ∀ m, P7832033444727920372.a (m + 1) =
      P7832033444727920372.a m + (P7832033444727920372.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P7832033444727920372.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : P7832033444727920372.a 0 = 0 := by
    norm_num [P7832033444727920372.a, hf10, Finset.sum_range_succ]
  have ha1 : P7832033444727920372.a 1 = 1 := by
    norm_num [P7832033444727920372.a, hf10, hf11, Finset.sum_range_succ]
  have ha2 : P7832033444727920372.a 2 = 4 := by
    norm_num [P7832033444727920372.a, hf10, hf11, hf12, Finset.sum_range_succ]
  have ha3 : P7832033444727920372.a 3 = 5 := by
    norm_num [P7832033444727920372.a, hf10, hf11, hf12, hf13, Finset.sum_range_succ]
  have ha4 : P7832033444727920372.a 4 = 6 := by
    norm_num [P7832033444727920372.a, hf10, hf11, hf12, hf13, hf14, Finset.sum_range_succ]
  have ha5 : P7832033444727920372.a 5 = 7 := by
    norm_num [P7832033444727920372.a, hf10, hf11, hf12, hf13, hf14, hf15, Finset.sum_range_succ]
  have hn0 : ([0, 1, 3, 1, 1, 1] : List ℤ).getD 0 0 = 0 := rfl
  have hn1 : ([0, 1, 3, 1, 1, 1] : List ℤ).getD 1 0 = 1 := rfl
  have hn2 : ([0, 1, 3, 1, 1, 1] : List ℤ).getD 2 0 = 3 := rfl
  have hn3 : ([0, 1, 3, 1, 1, 1] : List ℤ).getD 3 0 = 1 := rfl
  have hn4 : ([0, 1, 3, 1, 1, 1] : List ℤ).getD 4 0 = 1 := rfl
  have hn5 : ([0, 1, 3, 1, 1, 1] : List ℤ).getD 5 0 = 1 := rfl
  have hd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have hd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
  have hd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
  have hd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
  have hd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
  have hg0 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero, hn0]
  have hg1 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hg0, hn1, hd1]
  have hg2 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hg0, hg1, hn2, hd1, hd2]
  have hg3 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hg0, hg1, hg2, hn3, hd1, hd2, hd3]
  have hg4 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hg0, hg1, hg2, hg3, hn4, hd1, hd2, hd3, hd4]
  have hg5 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hg0, hg1, hg2, hg3, hg4, hn5, hd1, hd2, hd3, hd4, hd5]
  have hg_eq : ∀ m, A047314 (m + 1) = P876396491960630630.a m := by
    intro m
    simp [A047314]
  have hg_eq2 : ∀ m, SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m =
      A047314 (m + 1) := by
    intro m
    rw [hg_eq m]
    simp only [P876396491960630630.a, SequenceMachineLib.memo_apply]
  have hlenN : ∀ k, ([0, 1, 3, 1, 1, 1] : List ℤ).length ≤ k + 6 := by
    intro k
    show 6 ≤ k + 6
    omega
  have hlenD : ∀ k, ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ k + 6 + 1 := by
    intro k
    show 7 ≤ k + 6 + 1
    omega
  have hgrec : ∀ k, SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k + 6) =
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k + 5) +
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k + 1) -
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k := by
    intro k
    rw [SequenceMachineLib.ogf_eq_lags _ _ _ (hlenN k) (hlenD k)]
    have hlenVal : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 6 := rfl
    have hd01 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (0 + 1) 0 = -1 := rfl
    have hd11 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (1 + 1) 0 = 0 := rfl
    have hd21 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (2 + 1) 0 = 0 := rfl
    have hd31 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (3 + 1) 0 = 0 := rfl
    have hd41 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (4 + 1) 0 = -1 := rfl
    have hd51 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (5 + 1) 0 = 1 := rfl
    have hi01 : k + 6 - (0 + 1) = k + 5 := by omega
    have hi11 : k + 6 - (1 + 1) = k + 4 := by omega
    have hi21 : k + 6 - (2 + 1) = k + 3 := by omega
    have hi31 : k + 6 - (3 + 1) = k + 2 := by omega
    have hi41 : k + 6 - (4 + 1) = k + 1 := by omega
    have hi51 : k + 6 - (5 + 1) = k := by omega
    have hi1 : k + 6 - 1 = k + 5 := by omega
    have hi2 : k + 6 - 2 = k + 4 := by omega
    have hi3 : k + 6 - 3 = k + 3 := by omega
    have hi4 : k + 6 - 4 = k + 2 := by omega
    have hi5 : k + 6 - 5 = k + 1 := by omega
    have hi6 : k + 6 - 6 = k := by omega
    simp [hlenVal, Finset.sum_range_succ, hd1, hd2, hd3, hd4, hd5, hd6, hd01, hd11, hd21, hd31, hd41, hd51, hi1, hi2, hi3, hi4, hi5, hi6, hi01, hi11, hi21, hi31, hi41, hi51] <;> ring
  have hbrec : ∀ k, P7832033444727920372.a (k + 6) =
      P7832033444727920372.a (k + 5) + P7832033444727920372.a (k + 1) -
      P7832033444727920372.a k := by
    intro k
    have h1 : P7832033444727920372.a (k + 6) =
        P7832033444727920372.a (k + 5) + (P7832033444727920372.f1 (k + 6) : ℤ) := hdiff (k + 5)
    have h2 := hdiff k
    have hf : P7832033444727920372.f1 (k + 6) = P7832033444727920372.f1 (k + 1) := hf1per (k + 1)
    omega
  induction n using Nat.strong_induction_on
  rename_i n ih
  by_cases hn : n < 6
  · interval_cases n <;> simp [hg_eq, P876396491960630630.a, SequenceMachineLib.memo_apply, ha0, ha1, ha2, ha3, ha4, ha5, hg0, hg1, hg2, hg3, hg4, hg5]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    rw [hg_eq (k + 6)]
    simp only [P876396491960630630.a, SequenceMachineLib.memo_apply]
    rw [hbrec k, hgrec k, hg_eq2 (k + 5), hg_eq2 (k + 1), hg_eq2 k, ih (k + 5) (by omega), ih (k + 1) (by omega), ih k (by omega)]
