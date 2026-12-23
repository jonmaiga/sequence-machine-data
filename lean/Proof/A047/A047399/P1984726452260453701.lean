import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=3, a(3)=2` -/
theorem A047399.P1984726452260453701.correct : A047399.P1984726452260453701.Spec := by
  have hf0 : P1984726452260453701.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 3, 2] (fun n f1 => f1 (n - 3)) (n := 0) (by norm_num)
    exact h
  have hf1 : P1984726452260453701.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 3, 2] (fun n f1 => f1 (n - 3)) (n := 1) (by norm_num)
    exact h
  have hf2 : P1984726452260453701.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 3, 2] (fun n f1 => f1 (n - 3)) (n := 2) (by norm_num)
    exact h
  have hf3 : P1984726452260453701.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 3, 2] (fun n f1 => f1 (n - 3)) (n := 3) (by norm_num)
    exact h
  have hf_step3 : ∀ m, 1 ≤ m → P1984726452260453701.f1 (m + 3) = P1984726452260453701.f1 m := by
    intro m hm
    show SequenceMachineLib.rec [0, 3, 3, 2] (fun n f1 => f1 (n - 3)) (m + 3) =
      SequenceMachineLib.rec [0, 3, 3, 2] (fun n f1 => f1 (n - 3)) m
    rw [SequenceMachineLib.rec_of_le _ _ (show 4 ≤ m + 3 by omega)]
    simp [show m + 3 - 3 = m by omega, show m < m + 3 by omega]
  have hf_block : ∀ k, P1984726452260453701.f1 (3 * k + 1) = 3 ∧
      P1984726452260453701.f1 (3 * k + 2) = 3 ∧ P1984726452260453701.f1 (3 * k + 3) = 2 := by
    intro k
    induction k with
    | zero => exact ⟨hf1, hf2, hf3⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by ring, hf_step3 (3 * k + 1) (by omega), h1]
      · rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, hf_step3 (3 * k + 2) (by omega), h2]
      · rw [show 3 * (k + 1) + 3 = (3 * k + 3) + 3 by ring, hf_step3 (3 * k + 3) (by omega), h3]
  have hsum3 : ∀ m, (∑ j ∈ Finset.range (m + 3), P1984726452260453701.f1 j) =
      (∑ j ∈ Finset.range m, P1984726452260453701.f1 j) + P1984726452260453701.f1 m +
      P1984726452260453701.f1 (m + 1) + P1984726452260453701.f1 (m + 2) := by
    intro m
    rw [show m + 3 = (m + 2) + 1 by ring, Finset.sum_range_succ,
      show m + 2 = (m + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      show (m + 1) + 1 = m + 2 by ring]
  have hsum : ∀ k, (∑ j ∈ Finset.range (3 * k + 1), P1984726452260453701.f1 j) = 8 * k ∧
      (∑ j ∈ Finset.range (3 * k + 2), P1984726452260453701.f1 j) = 8 * k + 3 ∧
      (∑ j ∈ Finset.range (3 * k + 3), P1984726452260453701.f1 j) = 8 * k + 6 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [Finset.sum_range_succ, hf0]
      · simp [Finset.sum_range_succ, hf0, hf1]
      · simp [Finset.sum_range_succ, hf0, hf1, hf2]
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      obtain ⟨hb1, hb2, hb3⟩ := hf_block k
      obtain ⟨hn1, hn2, _hn3⟩ := hf_block (k + 1)
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by ring, hsum3, ih1, hb1,
          show 3 * k + 1 + 1 = 3 * k + 2 by ring, show 3 * k + 1 + 2 = 3 * k + 3 by ring, hb2, hb3]
        ring
      · rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, hsum3, ih2, hb2,
          show 3 * k + 2 + 1 = 3 * k + 3 by ring, show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by ring, hb3, hn1]
        ring
      · rw [show 3 * (k + 1) + 3 = (3 * k + 3) + 3 by ring, hsum3, ih3, hb3,
          show 3 * k + 3 + 1 = 3 * (k + 1) + 1 by ring, show 3 * k + 3 + 2 = 3 * (k + 1) + 2 by ring, hn1, hn2]
        ring
  have hR : ∀ m, A047399 (m + 1) = (3 * (m : ℤ) - ⌊(m : ℚ) / 3⌋) := fun m => rfl
  intro n
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩
  · have ha : P1984726452260453701.a (3 * k) =
        ∑ j ∈ Finset.range (3 * k + 1), P1984726452260453701.f1 j := rfl
    have hfloor : ⌊((3 * k : ℕ) : ℚ) / 3⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩ <;> linarith
    rw [ha, (hsum k).1, hR (3 * k), hfloor]
    push_cast
    ring
  · have ha : P1984726452260453701.a (3 * k + 1) =
        ∑ j ∈ Finset.range (3 * k + 2), P1984726452260453701.f1 j := rfl
    have hfloor : ⌊((3 * k + 1 : ℕ) : ℚ) / 3⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩ <;> linarith
    rw [ha, (hsum k).2.1, hR (3 * k + 1), hfloor]
    push_cast
    ring
  · have ha : P1984726452260453701.a (3 * k + 2) =
        ∑ j ∈ Finset.range (3 * k + 3), P1984726452260453701.f1 j := rfl
    have hfloor : ⌊((3 * k + 2 : ℕ) : ℚ) / 3⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩ <;> linarith
    rw [ha, (hsum k).2.2, hR (3 * k + 2), hfloor]
    push_cast
    ring
