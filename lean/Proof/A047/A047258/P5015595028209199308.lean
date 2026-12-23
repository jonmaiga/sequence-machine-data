import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[n²-∑[n]%3]` -/
theorem A047258.P5015595028209199308.correct : A047258.P5015595028209199308.Spec := by
  intro n
  have hA : A047258 (n + 1) = A047258.P9073791806533743364.a n := by
    simp [A047258]
  have hL : ∀ t, P5015595028209199308.a t =
      (2 * (t : ℤ) + 1) -
        (((∑ j ∈ Finset.range (t + 1 + 1), P5015595028209199308.f2 j) % 3 : ℕ) : ℤ) +
        (((∑ j ∈ Finset.range (t + 1), P5015595028209199308.f2 j) % 3 : ℕ) : ℤ) := by
    intro t
    simp only [P5015595028209199308.a, P5015595028209199308.f1,
      SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hS : ∀ k, (∑ j ∈ Finset.range (k + 3 + 1), P5015595028209199308.f2 j) % 3 =
      (∑ j ∈ Finset.range (k + 1), P5015595028209199308.f2 j) % 3 := by
    intro k
    have hexp : (∑ j ∈ Finset.range (k + 3 + 1), P5015595028209199308.f2 j) =
        (∑ j ∈ Finset.range (k + 1), P5015595028209199308.f2 j) + (3 * k + 6) := by
      have e1 : (∑ j ∈ Finset.range (k + 3 + 1), P5015595028209199308.f2 j) =
          (∑ j ∈ Finset.range (k + 3), P5015595028209199308.f2 j) +
            P5015595028209199308.f2 (k + 3) := Finset.sum_range_succ _ _
      have e2 : (∑ j ∈ Finset.range (k + 3), P5015595028209199308.f2 j) =
          (∑ j ∈ Finset.range (k + 2), P5015595028209199308.f2 j) +
            P5015595028209199308.f2 (k + 2) := Finset.sum_range_succ _ _
      have e3 : (∑ j ∈ Finset.range (k + 2), P5015595028209199308.f2 j) =
          (∑ j ∈ Finset.range (k + 1), P5015595028209199308.f2 j) +
            P5015595028209199308.f2 (k + 1) := Finset.sum_range_succ _ _
      rw [e1, e2, e3]
      simp only [P5015595028209199308.f2, SequenceMachineLib.memo_apply]
      ring
    rw [hexp]
    omega
  have hP : ∀ k,
      (((∑ j ∈ Finset.range (k + 3 + 1), P5015595028209199308.f2 j) % 3 : ℕ) : ℤ) =
        (((∑ j ∈ Finset.range (k + 1), P5015595028209199308.f2 j) % 3 : ℕ) : ℤ) := by
    intro k
    rw [hS k]
  have hRstep : ∀ m, A047258.P9073791806533743364.a (m + 4) =
      A047258.P9073791806533743364.a (m + 3) +
        A047258.P9073791806533743364.a (m + 1) -
        A047258.P9073791806533743364.a m := by
    intro m
    have hlen : ([0, 4, 5, 6] : List ℤ).length ≤ m + 4 := by
      have h4 : ([0, 4, 5, 6] : List ℤ).length = 4 := rfl
      omega
    simp only [A047258.P9073791806533743364.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega]
    rw [if_pos (show m + 3 < m + 4 by omega), if_pos (show m + 1 < m + 4 by omega),
      if_pos (show m < m + 4 by omega)] <;> rfl
  have hr0 : A047258.P9073791806533743364.a 0 = 0 := by
    simp only [A047258.P9073791806533743364.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < ([0, 4, 5, 6] : List ℤ).length by decide)] <;> decide
  have hr1 : A047258.P9073791806533743364.a 1 = 4 := by
    simp only [A047258.P9073791806533743364.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (1 : ℕ) < ([0, 4, 5, 6] : List ℤ).length by decide)] <;> decide
  have hr2 : A047258.P9073791806533743364.a 2 = 5 := by
    simp only [A047258.P9073791806533743364.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (2 : ℕ) < ([0, 4, 5, 6] : List ℤ).length by decide)] <;> decide
  have hr3 : A047258.P9073791806533743364.a 3 = 6 := by
    simp only [A047258.P9073791806533743364.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (3 : ℕ) < ([0, 4, 5, 6] : List ℤ).length by decide)] <;> decide
  have hl0 : P5015595028209199308.a 0 = 0 := by
    norm_num [P5015595028209199308.a, P5015595028209199308.f1,
      P5015595028209199308.f2, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hl1 : P5015595028209199308.a 1 = 4 := by
    norm_num [P5015595028209199308.a, P5015595028209199308.f1,
      P5015595028209199308.f2, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hl2 : P5015595028209199308.a 2 = 5 := by
    norm_num [P5015595028209199308.a, P5015595028209199308.f1,
      P5015595028209199308.f2, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hl3 : P5015595028209199308.a 3 = 6 := by
    norm_num [P5015595028209199308.a, P5015595028209199308.f1,
      P5015595028209199308.f2, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have key : ∀ k, P5015595028209199308.a k = A047258.P9073791806533743364.a k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    by_cases hk : k < 4
    · interval_cases k
      · rw [hl0, hr0]
      · rw [hl1, hr1]
      · rw [hl2, hr2]
      · rw [hl3, hr3]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      rw [hRstep m, ← IH (m + 3) (by omega), ← IH (m + 1) (by omega),
        ← IH m (by omega)]
      rw [hL (m + 4), hL (m + 3), hL (m + 1), hL m]
      have hpA : (((∑ j ∈ Finset.range (m + 4 + 1 + 1),
            P5015595028209199308.f2 j) % 3 : ℕ) : ℤ) =
          (((∑ j ∈ Finset.range (m + 1 + 1 + 1),
            P5015595028209199308.f2 j) % 3 : ℕ) : ℤ) := hP (m + 2)
      have hpB1 : (((∑ j ∈ Finset.range (m + 4 + 1),
            P5015595028209199308.f2 j) % 3 : ℕ) : ℤ) =
          (((∑ j ∈ Finset.range (m + 1 + 1),
            P5015595028209199308.f2 j) % 3 : ℕ) : ℤ) := hP (m + 1)
      have hpC : (((∑ j ∈ Finset.range (m + 3 + 1),
            P5015595028209199308.f2 j) % 3 : ℕ) : ℤ) =
          (((∑ j ∈ Finset.range (m + 1),
            P5015595028209199308.f2 j) % 3 : ℕ) : ℤ) := hP m
      rw [hpA, hpB1, hpC]
      push_cast
      ring
  rw [key n, hA]
