import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2-and(1, ∑[n])]-1` -/
theorem A047255.P8487396717263689901.correct : A047255.P8487396717263689901.Spec := by
  unfold P8487396717263689901.Spec
  intro n
  have hf2 : ∀ j, P8487396717263689901.f2 j = j := by
    intro j
    simp [P8487396717263689901.f2]
  have hadef : ∀ m, P8487396717263689901.a m = (∑ j ∈ Finset.range (m + 1), P8487396717263689901.f1 j) - 1 := by
    intro m
    simp [P8487396717263689901.a]
  have hf1def : ∀ m, P8487396717263689901.f1 m = 2 - ((Nat.land 1 (∑ j ∈ Finset.range (m + 1), P8487396717263689901.f2 j) : ℕ) : ℤ) := by
    intro m
    simp [P8487396717263689901.f1]
  have hland : ∀ x : ℕ, Nat.land 1 x = x % 2 := by
    intro x
    show (1 &&& x) = x % 2
    first
      | omega
      | exact Nat.land_one_left x
      | simp
      | (rw [Nat.land_comm]; exact Nat.land_one_right x)
  have hSadd : ∀ m, (∑ j ∈ Finset.range (m + 4 + 1), P8487396717263689901.f2 j) = (∑ j ∈ Finset.range (m + 1), P8487396717263689901.f2 j) + (4 * m + 10) := by
    intro m
    simp only [Finset.sum_range_succ, hf2]
    ring
  have hper : ∀ m, P8487396717263689901.f1 (m + 4) = P8487396717263689901.f1 m := by
    intro m
    rw [hf1def (m + 4), hf1def m, hland, hland, hSadd m]
    have hmod : ((∑ j ∈ Finset.range (m + 1), P8487396717263689901.f2 j) + (4 * m + 10)) % 2 = (∑ j ∈ Finset.range (m + 1), P8487396717263689901.f2 j) % 2 := by omega
    rw [hmod]
  have hf10 : P8487396717263689901.f1 0 = 2 := by
    rw [hf1def 0, hland]
    norm_num [hf2, Finset.sum_range_succ]
  have hf11 : P8487396717263689901.f1 1 = 1 := by
    rw [hf1def 1, hland]
    norm_num [hf2, Finset.sum_range_succ]
  have hf12 : P8487396717263689901.f1 2 = 1 := by
    rw [hf1def 2, hland]
    norm_num [hf2, Finset.sum_range_succ]
  have hf13 : P8487396717263689901.f1 3 = 2 := by
    rw [hf1def 3, hland]
    norm_num [hf2, Finset.sum_range_succ]
  have hf14 : P8487396717263689901.f1 4 = 2 := by
    simpa [hf10] using hper 0
  have hf15 : P8487396717263689901.f1 5 = 1 := by
    simpa [hf11] using hper 1
  have hf16 : P8487396717263689901.f1 6 = 1 := by
    simpa [hf12] using hper 2
  have hfour : ∀ k, P8487396717263689901.f1 k + P8487396717263689901.f1 (k + 1) + P8487396717263689901.f1 (k + 2) + P8487396717263689901.f1 (k + 3) = 6 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;> norm_num [hf10, hf11, hf12, hf13, hf14, hf15, hf16]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      have ih' := ih m (by omega)
      have h4m : P8487396717263689901.f1 m + P8487396717263689901.f1 (m + 1) + P8487396717263689901.f1 (m + 2) + P8487396717263689901.f1 (m + 3) = 6 := ih'
      have e1 : P8487396717263689901.f1 (m + 4 + 1) = P8487396717263689901.f1 (m + 1) := by
        have h := hper (m + 1)
        rwa [show m + 4 + 1 = m + 1 + 4 by ring]
      have e2 : P8487396717263689901.f1 (m + 4 + 2) = P8487396717263689901.f1 (m + 2) := by
        have h := hper (m + 2)
        rwa [show m + 4 + 2 = m + 2 + 4 by ring]
      have e3 : P8487396717263689901.f1 (m + 4 + 3) = P8487396717263689901.f1 (m + 3) := by
        have h := hper (m + 3)
        rwa [show m + 4 + 3 = m + 3 + 4 by ring]
      rw [hper m, e1, e2, e3]
      exact h4m
  have ha0 : P8487396717263689901.a 0 = 1 := by
    norm_num [hadef, hf10, Finset.sum_range_succ]
  have ha1 : P8487396717263689901.a 1 = 2 := by
    norm_num [hadef, hf10, hf11, Finset.sum_range_succ]
  have ha2 : P8487396717263689901.a 2 = 3 := by
    norm_num [hadef, hf10, hf11, hf12, Finset.sum_range_succ]
  have ha3 : P8487396717263689901.a 3 = 5 := by
    norm_num [hadef, hf10, hf11, hf12, hf13, Finset.sum_range_succ]
  have ha4 : ∀ m, P8487396717263689901.a (m + 4) = P8487396717263689901.a m + 6 := by
    intro m
    rw [hadef (m + 4), hadef m]
    simp only [Finset.sum_range_succ]
    have h4m : P8487396717263689901.f1 m + P8487396717263689901.f1 (m + 1) + P8487396717263689901.f1 (m + 2) + P8487396717263689901.f1 (m + 3) = 6 := hfour m
    have hp := hper m
    linarith
  have hb0 : P1071511240433996966.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [P1071511240433996966.a] using h
  have hb1 : P1071511240433996966.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [P1071511240433996966.a] using h
  have hb2 : P1071511240433996966.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [P1071511240433996966.a] using h
  have hb3 : P1071511240433996966.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [P1071511240433996966.a] using h
  have hb4 : ∀ m, P1071511240433996966.a (m + 4) = P1071511240433996966.a m + 6 := by
    intro m
    have hlen : ([1, 2, 3, 5] : List ℕ).length ≤ m + 4 := by
      show 4 ≤ m + 4
      omega
    have h := SequenceMachineLib.rec_of_le ([1, 2, 3, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := m + 4) hlen
    simp only [P1071511240433996966.a]
    rw [h]
    simp [show m < m + 4 by omega]
  have hR : ∀ m, A047255 (m + 1) = ((P1071511240433996966.a m : ℕ) : ℤ) := by
    intro m
    simp [A047255]
  have main : ∀ m, P8487396717263689901.a m = A047255 (m + 1) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · interval_cases m
      · rw [ha0, hR 0, hb0]
        norm_num
      · rw [ha1, hR 1, hb1]
        norm_num
      · rw [ha2, hR 2, hb2]
        norm_num
      · rw [ha3, hR 3, hb3]
        norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      have ih' := ih k (by omega)
      rw [ha4 k, ih', hR k, hR (k + 4), hb4 k]
      push_cast
      ring
  exact main n
