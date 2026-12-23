import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[((2*n+1)%3)²]+n-1` -/
theorem A047394.P15332320198274066917.correct : A047394.P15332320198274066917.Spec := by
  intro n
  have hL : ∀ k, P15332320198274066917.a k =
      ((∑ j ∈ Finset.range (k + 1), ((2 * j + 1) % 3) ^ 2 : ℕ) : ℤ) + ((k : ℤ) - 1) := by
    intro k
    simp only [P15332320198274066917.a, P15332320198274066917.f1, SequenceMachineLib.memo_apply]
  have hper41 : ∀ k, ((2 * (k + 4) + 1) % 3) ^ 2 = ((2 * (k + 1) + 1) % 3) ^ 2 := by
    intro k
    have hm : (2 * (k + 4) + 1) % 3 = (2 * (k + 1) + 1) % 3 := by omega
    rw [hm]
  have hsA : ∀ m, (∑ j ∈ Finset.range (m + 4 + 1), ((2 * j + 1) % 3) ^ 2) =
      (∑ j ∈ Finset.range (m + 3 + 1), ((2 * j + 1) % 3) ^ 2) + ((2 * (m + 4) + 1) % 3) ^ 2 := by
    intro m
    exact Finset.sum_range_succ _ _
  have hsB : ∀ m, (∑ j ∈ Finset.range (m + 1 + 1), ((2 * j + 1) % 3) ^ 2) =
      (∑ j ∈ Finset.range (m + 1), ((2 * j + 1) % 3) ^ 2) + ((2 * (m + 1) + 1) % 3) ^ 2 := by
    intro m
    exact Finset.sum_range_succ _ _
  have hstepL : ∀ m, P15332320198274066917.a (m + 4) =
      P15332320198274066917.a (m + 3) + P15332320198274066917.a (m + 1) - P15332320198274066917.a m := by
    intro m
    simp only [hL]
    rw [hsA m, hsB m, hper41 m]
    push_cast
    ring
  have hb0 : P15332320198274066917.a 0 = 0 := by
    simp only [hL, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hb1 : P15332320198274066917.a 1 = 1 := by
    simp only [hL, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hb2 : P15332320198274066917.a 2 = 6 := by
    simp only [hL, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hb3 : P15332320198274066917.a 3 = 8 := by
    simp only [hL, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hr0 : SequenceMachineLib.rec ([0, 1, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 0 := by
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hr1 : SequenceMachineLib.rec ([0, 1, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 1 := by
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hr2 : SequenceMachineLib.rec ([0, 1, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 6 := by
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hr3 : SequenceMachineLib.rec ([0, 1, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 8 := by
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hlen4 : ([0, 1, 6, 8] : List ℤ).length = 4 := rfl
  have key : ∀ k, P15332320198274066917.a k = SequenceMachineLib.rec ([0, 1, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro n IH
    by_cases hn : n < 4
    · interval_cases n
      · rw [hb0, hr0]
      · rw [hb1, hr1]
      · rw [hb2, hr2]
      · rw [hb3, hr3]
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hRstep : SequenceMachineLib.rec ([0, 1, 6, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 4) =
          SequenceMachineLib.rec ([0, 1, 6, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 3) +
          SequenceMachineLib.rec ([0, 1, 6, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 1) -
          SequenceMachineLib.rec ([0, 1, 6, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 6, 8] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4) (by omega)
        rw [h]
        simp [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
          show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega,
          show m + 1 < m + 4 by omega, show m < m + 4 by omega]
      rw [hRstep, ← IH (m + 3) (by omega), ← IH (m + 1) (by omega), ← IH m (by omega)]
      exact hstepL m
  rw [key n]
  simp [A047394, P528486563902415208.a]
