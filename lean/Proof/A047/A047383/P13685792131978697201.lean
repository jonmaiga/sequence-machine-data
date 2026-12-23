import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-2))]` with `a(0)=1, a(1)=4, a(2)=3` -/
theorem A047383.P13685792131978697201.correct : A047383.P13685792131978697201.Spec := by
  have hf0 : P13685792131978697201.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4, 3] (fun n f1 => f1 (n - 2)) (n := 0) (by norm_num)
    exact h
  have hf1 : P13685792131978697201.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4, 3] (fun n f1 => f1 (n - 2)) (n := 1) (by norm_num)
    exact h
  have hf2 : P13685792131978697201.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4, 3] (fun n f1 => f1 (n - 2)) (n := 2) (by norm_num)
    exact h
  have hf_step : ∀ n, 3 ≤ n → P13685792131978697201.f1 n = P13685792131978697201.f1 (n - 2) := by
    intro n hn
    show SequenceMachineLib.rec [1, 4, 3] (fun n f1 => f1 (n - 2)) n =
      SequenceMachineLib.rec [1, 4, 3] (fun n f1 => f1 (n - 2)) (n - 2)
    rw [SequenceMachineLib.rec_of_le _ _ (show [1, 4, 3].length ≤ n from hn)]
    simp [show n - 2 < n by omega]
  have hf_pair : ∀ k, P13685792131978697201.f1 (2 * k + 1) = 4 ∧
      P13685792131978697201.f1 (2 * k + 2) = 3 := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hf1, by simpa using hf2⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      constructor
      · have heq : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
        rw [heq, hf_step (2 * k + 1 + 2) (by omega),
          show 2 * k + 1 + 2 - 2 = 2 * k + 1 by omega, ih1]
      · have heq : 2 * (k + 1) + 2 = 2 * k + 2 + 2 := by ring
        rw [heq, hf_step (2 * k + 2 + 2) (by omega),
          show 2 * k + 2 + 2 - 2 = 2 * k + 2 by omega, ih2]
  have hsum_pair : ∀ k, (∑ j ∈ Finset.range (2 * k + 1), P13685792131978697201.f1 j) = 7 * k + 1 ∧
      (∑ j ∈ Finset.range (2 * k + 2), P13685792131978697201.f1 j) = 7 * k + 5 := by
    intro k
    induction k with
    | zero => constructor <;> simp [Finset.sum_range_succ, hf0, hf1]
    | succ k ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      constructor
      · have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by ring
        rw [h1, Finset.sum_range_succ, ih_odd, (hf_pair k).2]
        ring
      · have h2 : 2 * (k + 1) + 2 = (2 * k + 3) + 1 := by ring
        have h3 : 2 * k + 3 = (2 * k + 2) + 1 := by ring
        have hfodd : P13685792131978697201.f1 (2 * k + 2 + 1) = 4 := by
          have htmp := (hf_pair (k + 1)).1
          have heqtmp : 2 * (k + 1) + 1 = 2 * k + 2 + 1 := by ring
          rw [heqtmp] at htmp
          exact htmp
        rw [h2, Finset.sum_range_succ, h3, Finset.sum_range_succ, ih_odd, (hf_pair k).2, hfodd]
        ring
  intro n
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · have ha : P13685792131978697201.a (2 * k) =
        ∑ j ∈ Finset.range (2 * k + 1), P13685792131978697201.f1 j := rfl
    have hR : A047383 (2 * k + 1) = ⌈(7 * (((2 * k : ℕ) : ℚ)) + 2) / 2⌉ := rfl
    have hceil : ⌈(7 * (((2 * k : ℕ) : ℚ)) + 2) / 2⌉ = 7 * (k : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [ha, (hsum_pair k).1, hR, hceil]; push_cast; ring
  · have ha : P13685792131978697201.a (2 * k + 1) =
        ∑ j ∈ Finset.range (2 * k + 1 + 1), P13685792131978697201.f1 j := rfl
    have hR : A047383 (2 * k + 1 + 1) = ⌈(7 * (((2 * k + 1 : ℕ) : ℚ)) + 2) / 2⌉ := rfl
    have hceil : ⌈(7 * (((2 * k + 1 : ℕ) : ℚ)) + 2) / 2⌉ = 7 * (k : ℤ) + 5 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [ha, show 2 * k + 1 + 1 = 2 * k + 2 by ring, (hsum_pair k).2, hR, hceil]; push_cast; ring
