import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, n%2)]-3` -/
theorem A047341.P594300961612045761.correct : A047341.P594300961612045761.Spec := by
  intro n
  have hf0 : P594300961612045761.f1 0 = 6 := by
    simp [P594300961612045761.f1]
  have hf1 : P594300961612045761.f1 1 = 1 := by
    simp [P594300961612045761.f1]
  have hf2 : P594300961612045761.f1 2 = 6 := by
    simp [P594300961612045761.f1]
  have hfper : ∀ j : ℕ, P594300961612045761.f1 (j + 2) = P594300961612045761.f1 j := by
    intro j
    have hmod : (j + 2) % 2 = j % 2 := by omega
    simp only [P594300961612045761.f1, SequenceMachineLib.memo_apply, hmod]
  have hn0 : ([3, 1, 3] : List ℤ).getD 0 0 = 3 := by decide
  have hn1 : ([3, 1, 3] : List ℤ).getD 1 0 = 1 := by decide
  have hn2 : ([3, 1, 3] : List ℤ).getD 2 0 = 3 := by decide
  have hd1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have hd2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := by decide
  have hd3 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := by decide
  have hb0 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 0 = 3 := by
    rw [SequenceMachineLib.ogf_zero, hn0]
  have hb1 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 1 = 4 := by
    have h := SequenceMachineLib.ogf_apply [3, 1, 3] [1, -1, -1, 1] 1
    simp [Finset.sum_range_succ, hb0, hn1, hd1] at h
    linarith [h]
  have hb2 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 2 = 10 := by
    have h := SequenceMachineLib.ogf_apply [3, 1, 3] [1, -1, -1, 1] 2
    simp [Finset.sum_range_succ, hb0, hb1, hn2, hd1, hd2] at h
    linarith [h]
  have hlag : ∀ k : ℕ, SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (k + 3) =
      SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (k + 2) +
      SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (k + 1) -
      SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] k := by
    intro k
    have h := SequenceMachineLib.ogf_eq_lags [3, 1, 3] [1, -1, -1, 1] (k + 3)
      (by exact Nat.le_add_left 3 k) (by exact Nat.le_add_left 4 k)
    simp [Finset.sum_range_succ, hd1, hd2, hd3] at h
    linarith [h]
  have hL0 : ((∑ j ∈ Finset.range (0 + 1), P594300961612045761.f1 j : ℕ) : ℤ) - 3 = 3 := by
    norm_num [Finset.sum_range_succ, hf0]
  have hL1 : ((∑ j ∈ Finset.range (1 + 1), P594300961612045761.f1 j : ℕ) : ℤ) - 3 = 4 := by
    norm_num [Finset.sum_range_succ, hf0, hf1]
  have hL2 : ((∑ j ∈ Finset.range (2 + 1), P594300961612045761.f1 j : ℕ) : ℤ) - 3 = 10 := by
    norm_num [Finset.sum_range_succ, hf0, hf1, hf2]
  have key : ∀ m : ℕ, ((∑ j ∈ Finset.range (m + 1), P594300961612045761.f1 j : ℕ) : ℤ) - 3 =
      SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 3
      · interval_cases m
        · rw [hL0, hb0]
        · rw [hL1, hb1]
        · rw [hL2, hb2]
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 3 := ⟨m - 3, by omega⟩
        rw [hlag k, ← IH (k + 2) (by omega), ← IH (k + 1) (by omega), ← IH k (by omega)]
        have hsA : (∑ j ∈ Finset.range (k + 1 + 1), P594300961612045761.f1 j) =
            (∑ j ∈ Finset.range (k + 1), P594300961612045761.f1 j) +
            P594300961612045761.f1 (k + 1) :=
          Finset.sum_range_succ _ _
        have hsB : (∑ j ∈ Finset.range (k + 2 + 1), P594300961612045761.f1 j) =
            (∑ j ∈ Finset.range (k + 1 + 1), P594300961612045761.f1 j) +
            P594300961612045761.f1 (k + 2) :=
          Finset.sum_range_succ _ _
        have hsC : (∑ j ∈ Finset.range (k + 3 + 1), P594300961612045761.f1 j) =
            (∑ j ∈ Finset.range (k + 2 + 1), P594300961612045761.f1 j) +
            P594300961612045761.f1 (k + 3) :=
          Finset.sum_range_succ _ _
        have hper : P594300961612045761.f1 (k + 3) = P594300961612045761.f1 (k + 1) :=
          hfper (k + 1)
        rw [hsC, hsB, hsA]
        push_cast
        rw [hper]
        ring
  simp only [P594300961612045761.a, A047341,
    A047341.P14470691020083253190.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact key n
